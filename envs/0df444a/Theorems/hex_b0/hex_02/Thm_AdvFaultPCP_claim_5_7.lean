-- Prove2me | Theorems.hex_b0.hex_02.Thm_AdvFaultPCP_claim_5_7
-- name    : AdvFaultPCP.claim_5_7
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:23.270513+00:00
-- url     : https://prove2.me/theorems/b0024170-69f6-5f33-a468-f715ccc73c49
-- title:
--   Claim 5.7: the alphabet-reduced circuit of (50) is a mending fault-detecting gadget for R̄ with Theorem 5.1 Item 1's thresholds (corrected: per-timestep E_run)
-- statement:
--   Let $\mathbb F_q\supseteq\mathbb F_r$, $q=r^\kappa$, and $\phi:\mathbb F_r^\kappa\simeq\mathbb F_q$ $\mathbb F_r$-linear with $\phi|_{\mathbb F_r\times0}=\iota$. Suppose the $q$-ary gadget (50) $(\tilde{\mathcal R},(2^{\tilde N}|_{\ge\tilde\lambda_{run}})^{\sqcup\tilde T},\tilde D_{in},\tilde D_{out},\bigsqcup_t2^{\tilde E_{det,t}}|_{\ge\tilde\lambda_{det}})$ is a mending fault-detecting gadget (Definition 5.4) for $\bar{\mathcal R}(\cdot):\mathbb F_r^{K_{in}}\to\mathbb F_r^{K_{out}}$. Let $\mathcal R$ be the $r$-ary circuit on $[\kappa]\times\tilde N$ replacing every gate of $\tilde{\mathcal R}$ by a circuit of Lemma 5.3 (time $\kappa^3\tilde T$), $E_{det,t}=[\kappa]\times\tilde E_{det,t/\kappa^3}$ for $t\in\kappa^3[\tilde T]$ and $\emptyset$ otherwise (51), and the $r$-ary codes $\mathrm{Enc}=(\phi^{-1})^{\sqcup[n]^u}\circ\mathrm{Enc}_{q}\circ\iota^{\sqcup K}$. If $\lambda_{run}\ge0$, $\tilde\lambda_{run}=3\kappa^3\lambda_{run}$ and (53) $\lambda_{in}\le\tilde\lambda_{in}$, $\kappa\tilde\lambda_{out}\le\lambda_{out}$, $\lambda_{det}\le\tilde\lambda_{det}$ hold, then (52) $(\mathcal R,(2^N|_{\ge\lambda_{run}})^{\sqcup T},D_{in},D_{out},\bigsqcup_t2^{E_{det,t}}|_{\ge\lambda_{det}})$ is a mending fault-detecting gadget for $\bar{\mathcal R}(\cdot)$.
--
--   Differences from the source:
--   - reading: claim inside a proof, about the objects constructed there → stated for all objects with the properties the proof has established before the claim (as hypotheses); reason: a claim inside a proof is about those objects; this contains the paper's claim for them
--   - reading: D_in, D_out, λ_run, λ_in, λ_out, λ_det as in Item 1 of Theorem 5.1 and λ̃ as in (45) → any thresholds satisfying λ̃_run = 3κ³λ_run and the inequalities (53); reason: (53) is all the proof uses; the thresholds of Theorem 5.1 satisfy it for |N̄| large (p. 61)
--   - correction: E_run = 2^N|≥λ_run in (52) → (2^N|≥λ_run)^{⊔T} (per timestep); reason: notation: a fault lives on N^{⊔T}; the proof says "a fault with weight < λ_run in each timestep" (p. 61), as in Theorem 4.1 (22)
--   - encoding: codeword dits of the r-ary codes → [n]^u × [κ], dit (j, c) on (c, ẽ(j)); reason: the paper's (ϕ^{-1})^{⊔[n]^u}
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - reading: Definition 2.18 Item 1: for every x and every E in E_det, R(Enc_in x) in Enc_out(O(x)) and E is disjoint from supp tran → for every x, R(Enc_in x) in Enc_out(O(x)); and for every E in E_det, E disjoint from supp tran; reason: with E_det empty the printed quantifier order would drop the correctness requirement, contradicting Fact 2.19 (fault-tolerant = fault-detecting with E_det empty)
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Claim 5.7 (proof of Theorem 5.1), p. 60

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets
import Definitions.hex_13.hex_45.Def_AdvFaultPCP_AlphabetSim

set_option autoImplicit false

namespace AdvFaultPCP

/-- Claim 5.7 (proof of Theorem 5.1, Item 1; arXiv:2608.16860v1, pp. 60-62), stated over the
objects of the proof. `F_q ⊇ F_r` with `q = r^κ`, `ϕ : F_r^κ ≃ F_q` `F_r`-linear with
`ϕ|_{F_r × 0^{κ-1}} = ι`. The `q`-ary gadget (50) `(R̃, (2^{Ñ}|_{≥λ̃_run})^{⊔T̃}, D̃_in, D̃_out,
⊔_t 2^{Ẽ_{det,t}}|_{≥λ̃_det})`, `D̃_α = (C_α, Enc_α, 2^{[n]^u}|_{≥λ̃_α})`, is a mending fault-detecting
gadget in the sense of Definition 5.4 for `R̄(·) : F_r^{K_in} → F_r^{K_out}`. `R` is the `r`-ary
circuit on `[κ] × Ñ` obtained from `R̃` by replacing every gate by a circuit `R_G` of Lemma 5.3
(time `κ³ T̃`), and `E_{det,t} = [κ] × Ẽ_{det,t/κ³}` for `t ∈ κ³ [T̃]`, `∅` otherwise
(Equation (51)). The `r`-ary codes are `Enc_{C(r, …)} = (ϕ^{-1})^{⊔[n]^u} ∘ Enc_α ∘ ι^{⊔K_α}`.
If `λ_run ≥ 0`, `λ̃_run = 3κ³ λ_run`, and (53) `λ_in ≤ λ̃_in`, `κ λ̃_out ≤ λ_out`,
`λ_det ≤ λ̃_det` hold, then (52) `(R, (2^N|_{≥λ_run})^{⊔T}, D_in, D_out, ⊔_t 2^{E_{det,t}}|_{≥λ_det})`
with `D_α = (C(r, …), Enc_{C(r, …)}, 2^{[n]^u × [κ]}|_{≥λ_α})` is a mending fault-detecting gadget
for `R̄(·)`. (The thresholds of Theorem 5.1, Item 1, satisfy (53) for `|N̄|` large.) -/
theorem claim_5_7 {Fr Fq : Type} [Field Fr] [Fintype Fr] [Field Fq] [Fintype Fq] [Algebra Fr Fq]
    (κ : ℕ) (hκ : 1 ≤ κ) (hq : Fintype.card Fq = Fintype.card Fr ^ κ)
    (ϕ : (Fin κ → Fr) ≃ₗ[Fr] Fq) (hϕ : ∀ a : Fr, ϕ (Pi.single ⟨0, hκ⟩ a) = algebraMap Fr Fq a)
    {ι Kin Kout Nt : Type} [Fintype ι] [Fintype Kin] [Fintype Kout] [Fintype Nt] [DecidableEq Nt]
    (Cin Cout : Submodule Fq (ι → Fq)) (EncIn : (Kin → Fq) ≃ₗ[Fq] Cin)
    (EncOut : (Kout → Fq) ≃ₗ[Fq] Cout) (Rbar : (Kin → Fr) → (Kout → Fr))
    (Rt : Circuit Fq Nt) (ein eout : ι → Nt) (Et : ℕ → Finset Nt)
    (lamRun lamIn lamOut lamDet lamRunT lamInT lamOutT lamDetT : ℝ) (hrun : 0 ≤ lamRun)
    (hRunT : lamRunT = 3 * (κ : ℝ) ^ 3 * lamRun) (hIn : lamIn ≤ lamInT)
    (hOut : (κ : ℝ) * lamOutT ≤ lamOut) (hDet : lamDet ≤ lamDetT)
    (h50 : IsFDGadget Rt ein eout (perStep (atLeast lamRunT) Rt.T)
        (DCode.ofSub (Fr := Fr) EncIn lamInT) (DCode.ofSub (Fr := Fr) EncOut lamOutT)
        (detFamily Rt.T Et lamDetT) {Rbar} ∧
      IsMending Rt ein eout (perStep (atLeast lamRunT) Rt.T)
        (DCode.ofSub (Fr := Fr) EncOut lamOutT) (detFamily Rt.T Et lamDetT) {Rbar})
    (R : Circuit Fr (Fin κ × Nt)) (hsim : IsLiftSimulation ϕ Rt R) :
    let E : ℕ → Finset (Fin κ × Nt) := fun t =>
      if κ ^ 3 ∣ t then Finset.univ ×ˢ Et (t / κ ^ 3) else ∅
    IsFDGadget R (fun p : ι × Fin κ => (p.2, ein p.1)) (fun p : ι × Fin κ => (p.2, eout p.1))
        (perStep (atLeast lamRun) R.T) (liftDCode ϕ EncIn lamIn) (liftDCode ϕ EncOut lamOut)
        (detFamily R.T E lamDet) {Rbar} ∧
      IsMending R (fun p : ι × Fin κ => (p.2, ein p.1)) (fun p : ι × Fin κ => (p.2, eout p.1))
        (perStep (atLeast lamRun) R.T) (liftDCode ϕ EncOut lamOut) (detFamily R.T E lamDet)
        {Rbar} := by sorry

end AdvFaultPCP
