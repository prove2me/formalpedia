-- Prove2me | Theorems.hex_53.hex_89.Thm_QCatCVQC_lemma_2
-- name    : QCatCVQC.lemma_2
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:58.788743+00:00
-- url     : https://prove2.me/theorems/53890c4a-fd65-5555-98d9-8812bbc9e9f0
-- title:
--   Lemma 2 — controlled computation between evaluation and Recover
-- statement:
--   Let $U=\sum_xU_x\otimes|x\rangle\langle x|$ be a unitary on registers $\mathcal A,\mathcal B$ ($\mathcal B=\{0,1\}^N$) and $(pp,td)$ a key of a dual-mode trapdoor family with averaged recovery error $d=\tfrac12\|\mathsf{Recover}_{td}\circ\mathsf{Exp}_{pp}-\mathrm{Id}\|_\diamond$. Then
--
--   $$\tfrac12\big\|(I_{\mathcal A}\otimes\mathsf{Recover}_{td})\circ(\mathcal U\otimes I)\circ(I_{\mathcal A}\otimes\mathsf{Exp}_{pp})-\mathcal U\big\|_\diamond\le d,$$
--
--   $\mathcal U(\rho)=U\rho U^\dagger$, the ancillas of $\mathsf{Exp}$ initialized internally and discarded with the measured output by $\mathsf{Recover}$. The same bound holds after applying any channel to the outputs (in particular after measuring any output register). If every pure input with a reference has conditional recovery error above $\tau$ with probability at most $\beta$, then $d\le\tau+\beta$. Averaging over the setup adds at most $\nu_{\mathrm{recovery}}$: if $d\le D$ on all good recovery keys and the good event has probability at least $1-\nu$, the setup-averaged channel is within $D+\nu$ of $\mathcal U$.
--
--   This is the tool that lets the gentle compiler compute on committed messages and then erase the commitments (Claim 2).
--
--   Differences from the source:
--   - generalization: for every recovery key satisfying Good_recovery → for every key, with that key's averaged error d; reason: the bound uses no property of good keys; on good keys it is the source's statement
--   - generalization: the same bound after measuring any output register in both experiments → the same bound after any channel applied to both outputs; reason: a measurement is a channel
--   - reading: averaging over setup adds at most ν_recovery → if d ≤ D on good keys and Pr[good] ≥ 1 − ν then the setup-averaged channel is within D + ν; reason: explicit form of the sentence
--   - encoding: the conditional threshold τ → hypothesis τ ≥ 0 in the third conjunct; reason: τ is a trace-distance threshold (negligible in Definition 10)
--   - encoding: Exp with the prepared randomness state → Exp with the ideal state Σ_r √p(r)|r⟩; reason: the preparation error is part of Definition 10's implementation bound
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 22 (PDF 25), Lemma 2

import Mathlib
import Definitions.hex_7a.hex_14.Def_QCatCVQC_DMTF_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Lemma 2** (arXiv:2602.09282v2, p. 22, PDF 25). Let `U = Σ_x U_x ⊗ |x⟩⟨x|` be a unitary on
registers `A, B` (`B = {0,1}^N`). For a key `(pp, td)` of a dual-mode trapdoor family, let
`d = ½‖Recover_td ∘ Exp_pp − Id‖_⋄` be the averaged half-diamond error. Then
1. `½‖(I_A ⊗ Recover_td) ∘ (U ⊗ I) ∘ (I_A ⊗ Exp_pp) − U‖_⋄ ≤ d` (the ancillas of `Exp` initialized
   internally, `Recover` discarding them and the measured output);
2. the same bound holds after applying any channel (in particular measuring any output register) in
   both experiments;
3. if for every pure input with a reference the conditional recovery error exceeds `τ` with
   probability at most `β` (`(1 − τ)`-state recovery, conditional failure `β`), then `d ≤ τ + β`;
4. averaging over the setup adds at most `ν_recovery`: if `d ≤ D` on every good recovery key and the
   good event has probability `≥ 1 − ν`, the setup-averaged channel is within `D + ν` of `U`. -/
theorem lemma_2 {G : GateSet} (F : DMTF G) (l : ℕ) (A : Type) [Fintype A] [DecidableEq A]
    (hp : ∀ pp r, 0 ≤ F.pmass l pp r) (hsum : ∀ pp, ∑ r, F.pmass l pp r = 1)
    (hw : F.N l + F.rlen l ≤ F.recW l)
    (Ux : Bits (F.N l) → Matrix A A ℂ) (hU : ∀ x, Ux x ∈ Matrix.unitaryGroup A ℂ) :
    (∀ (pp : Bits (F.ppLen l)) (td : Bits (F.tdLen l)),
      halfDiamond (F.l2Chan l pp td Ux) (conjBy (ctrlU Ux)) ≤ F.avgErr l pp td) ∧
    (∀ (pp : Bits (F.ppLen l)) (td : Bits (F.tdLen l)) (κ : Type) [Fintype κ] [DecidableEq κ]
      (Φ : Superop (A × Bits (F.N l)) κ), IsChannel Φ →
      halfDiamond (fun ρ => Φ (F.l2Chan l pp td Ux ρ)) (fun ρ => Φ (conjBy (ctrlU Ux) ρ)) ≤
        F.avgErr l pp td) ∧
    (∀ (pp : Bits (F.ppLen l)) (td : Bits (F.tdLen l)) (τ β : ℝ), 0 ≤ τ →
      (∀ (B : Type) [Fintype B] [DecidableEq B] (ψ : Bits (F.N l) × B → ℂ), IsUnitVec ψ →
        (∑ y, if τ < traceDist (F.recovered l pp td ψ y) (proj ψ)
          then (star (F.expVec l pp ψ y) ⬝ᵥ F.expVec l pp ψ y).re else 0) ≤ β) →
      F.avgErr l pp td ≤ τ + β) ∧
    (∀ D ν : ℝ, (∀ key, F.goodRec l key → F.avgErr l key.1 key.2 ≤ D) →
      1 - ν ≤ F.setupProb l false (F.goodRec l) →
      halfDiamond (fun ρ => ∑ c : Bits (F.scoins l), (1 / 2 ^ F.scoins l : ℂ) •
          F.l2Chan l (F.setup l false c).1 (F.setup l false c).2 Ux ρ)
        (conjBy (ctrlU Ux)) ≤ D + ν) := by sorry

end QCatCVQC
