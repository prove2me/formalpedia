-- Prove2me | Theorems.hex_65.hex_0e.Thm_AdvFaultPCP_claim_6_5
-- name    : AdvFaultPCP.claim_6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:48:41.693945+00:00
-- url     : https://prove2.me/theorems/650e720a-0230-5d1a-96ed-e7ab41e791ef
-- title:
--   Claim 6.5: soundness — if R is unsatisfiable, every assignment of the CSP leaves ≥ m/(log m)^{O(1/ε)} constraints unsatisfied (corrected: detector constraints only at timesteps with |E_det,t| ≥ λ_det)
-- statement:
--   Fix a finite gate set over $\mathbb F_2$, the constants $c_1,c_2,\bar C$ of Claim 6.3 and $\eta>1$. There is $C>0$ such that for every $\varepsilon>0$ there is $s_0$ such that: for every circuit $\mathcal R$ with one output dit, size $s\ge s_0$ and $\mathcal R(x)=1$ for all $x$; every $\bar{\mathcal R}$ over $\mathcal G'$ with $c_1s\le|\bar N|\le c_2s$, $\bar T\le\bar C$ and ($\bar{\mathcal R}$ has an all-0 output iff $\mathcal R$ has output 0); every $M\in[|\bar N|^{1+\varepsilon'},|\bar N|^{1+4\varepsilon'}]$, $\varepsilon'=\varepsilon/16$; and every mending fault-detecting gadget $(\mathcal R',(2^{N'}|_{\ge\lambda_{run}})^{\sqcup T'},D_{in},D_{out},\bigsqcup_{t'}2^{E_{det,t'}}|_{\ge\lambda_{det}})$ for $\bar{\mathcal R}(\cdot)$ over $\mathcal G'$ with output-code distance $\ge M/2^{32}$, $\lambda_{in}=M/2^{32}$, $\lambda_{run}=\lambda_{det}=M/(2^{64}(\log|\bar N|)^{16\eta/\varepsilon'})$, $\lambda_{out}=M/2^{64}$, space $\le(\log|\bar N|)^2M$ and time $\le\max(\bar T,1)(\log|\bar N|)^{8/\varepsilon'}$, every assignment of $\mathcal P=\mathcal P(\mathcal R',E_{det})$ with $m$ constraints leaves at least $m/(\log m)^{C\max(1,1/\varepsilon)}$ constraints unsatisfied.
--
--   Differences from the source:
--   - reading: claim inside a proof, about the objects constructed there → stated for all objects with the properties the proof has established before the claim (as hypotheses); reason: a claim inside a proof is about those objects; this contains the paper's claim for them
--   - reading: R̄ from Claim 6.3 and R′ from Theorem 5.1 Item 1 with r = 2, ε′ = ε/16 (pp. 68-69) → any R̄ with the properties of Claim 6.3 (its constants fixed first) and any mending fault-detecting gadget R′ with the parameters of p. 69; time hypothesis with max(T̄, 1); reason: the properties the proof uses; max(T̄,1) matches the repaired time bound of Theorem 5.1
--   - reading: m/(log m)^{O(1/ε)} → m/(log₂ m)^{C·max(1, 1/ε)}, C chosen before ε (and depending on η and the gate set); reason: O(1/ε) is an asymptotic bound for small ε: the proof applies Theorem 5.1 with ε′ = ε/16 < 1/8 and its own bounds ((63), p. 69: m ≤ M·(log|N̄|)^{O(1/ε)}, with the space factor (log|N̄|)²) give exponents of the form C(1 + 1/ε); for fixed ε, s₀(ε) absorbs the constants, so C·max(1, 1/ε) is the paper's O(1/ε) (equal to C/ε for ε ≤ 1); not a refutation of the printed statement
--   - correction: P with a detector constraint for every detector dit → cspOfGadget: detector constraints only at timesteps with |E_{det,t}| ≥ λ_det; reason: the repair of Claim 6.4; the detection event of Definition 2.18 lies inside such a timestep, so the soundness argument is unchanged
--   - encoding: log → Real.logb 2; reason: logarithms are base 2 (Section 5.2, p. 55)
--   - encoding: circuit R = (R_1, ..., R_T) with layer maps F_q^{N_{t-1}} -> F_q^{N_t} and faults F_t : F_q^{N_t} -> F_q^{N_t} → Circuit with active sets act t and layer maps on full states, always masked to the active set; faults likewise; supports as pairs (dit, timestep); reason: every map between the active-dit spaces arises and only the induced map is used; no instance changes
--   - encoding: codeword dits of D_in, D_out labelled by the input and output dits N_in, N_out → label maps ein, eout, required (IOLabels) to be bijections onto act 0 and act T; reason: the labelling is the identification the paper fixes; no instance changes
--   - reading: Definition 2.18 Item 1: for every x and every E in E_det, R(Enc_in x) in Enc_out(O(x)) and E is disjoint from supp tran → for every x, R(Enc_in x) in Enc_out(O(x)); and for every E in E_det, E disjoint from supp tran; reason: with E_det empty the printed quantifier order would drop the correctness requirement, contradicting Fact 2.19 (fault-tolerant = fault-detecting with E_det empty)
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Claim 6.5 (proof of Theorem 6.2), p. 70

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
import Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets
import Definitions.hex_58.hex_af.Def_AdvFaultPCP_Syntax

set_option autoImplicit false

namespace AdvFaultPCP

/-- Claim 6.5 (soundness; proof of Theorem 6.2, arXiv:2608.16860v1, p. 70), stated over the
objects of the proof. Fix a finite gate set `gate : ι → Gate F_2`, the constants `c₁, c₂, C̄` of
Claim 6.3 and `η > 1`. There is `C > 0` such that for every `ε > 0` there is `s₀` such that: for
every circuit `R` over the gate set with one output dit, size `s ≥ s₀` and `R(x) = 1` for every
input `x`; every circuit `R̄` over `G' = {Init, Term, X^*, CX^*, CCX^*}` on `F_2` with
`c₁ s ≤ |N̄| ≤ c₂ s`, `T̄ ≤ C̄` and (`R̄` has an all-`0` output) iff (`R` has output `0`); every
`M ∈ [|N̄|^{1+ε'}, |N̄|^{1+4ε'}]` with `ε' = ε/16`; every mending fault-detecting gadget
`(R', (2^{N'}|_{≥λ_run})^{⊔T'}, D_in, D_out, ⊔_t 2^{E_{det,t}}|_{≥λ_det})` for `R̄(·)` over `F_2` with
codes of length `n'`, output code of distance `≥ M/2^{32}`, `λ_in = M/2^{32}`,
`λ_run = λ_det = M/(2^{64} (log |N̄|)^{16η/ε'})`, `λ_out = M/2^{64}`, space `≤ (log |N̄|)² M` and
time `≤ max(T̄, 1) (log |N̄|)^{8/ε'}` (the gadget of Theorem 5.1, Item 1): every assignment of the
CSP `P = P(R', E_det)` with `m` constraints leaves at least `m/(log m)^{C max(1, 1/ε)}` constraints
unsatisfied. -/
theorem claim_6_5 (ι : Type) [Fintype ι] (gate : ι → Gate (ZMod 2)) (c1 c2 Cb : ℝ)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hCb : 0 < Cb) (η : ℝ) (hη : 1 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ s0 : ℕ,
    ∀ R : GCirc (Option ι), R.WF (optGate gate) →
      ((R.toCircuit (optGate gate)).act R.T).card = 1 →
      s0 ≤ R.size (optGate gate) →
      (∀ x, (R.toCircuit (optGate gate)).OutputsConst x 1) →
    ∀ Rb : GCirc (StdLabel (ZMod 2)), Rb.WF StdLabel.gate →
      let Rbar := Rb.toCircuit (StdLabel.gate (F := ZMod 2))
      let Nb : ℕ := Rbar.spaceSet.card
      let ε' : ℝ := ε / 16
      c1 * (R.size (optGate gate) : ℝ) ≤ Nb → (Nb : ℝ) ≤ c2 * (R.size (optGate gate) : ℝ) →
      (Rb.T : ℝ) ≤ Cb →
      ((∃ z, Rbar.OutputsConst z 0) ↔ ∃ x, (R.toCircuit (optGate gate)).OutputsConst x 0) →
    ∀ (M : ℕ) {nin nout : ℕ} (Cin : Submodule (ZMod 2) (Fin nin → ZMod 2))
      (Cout : Submodule (ZMod 2) (Fin nout → ZMod 2))
      (Encin : (↥(Rbar.act 0) → ZMod 2) ≃ₗ[ZMod 2] Cin)
      (Encout : (↥(Rbar.act Rb.T) → ZMod 2) ≃ₗ[ZMod 2] Cout),
      (Nb : ℝ) ^ (1 + ε') ≤ M → (M : ℝ) ≤ (Nb : ℝ) ^ (1 + 4 * ε') →
      DistAtLeast Cout ((M : ℝ) / 2 ^ 32) →
    ∀ (R' : GCirc (StdLabel (ZMod 2))) (ein : Fin nin → ℕ) (eout : Fin nout → ℕ)
      (det : ℕ → Finset ℕ), R'.WF StdLabel.gate →
      let Rp := R'.toCircuit (StdLabel.gate (F := ZMod 2))
      let lam : ℝ := (M : ℝ) / (2 ^ 64 * Real.logb 2 Nb ^ (16 * η / ε'))
      let P := cspOfGadget R' det lam
      (Rp.spaceSet.card : ℝ) ≤ Real.logb 2 Nb ^ 2 * M →
      (R'.T : ℝ) ≤ max (Rb.T : ℝ) 1 * Real.logb 2 Nb ^ (8 / ε') →
      IsFDGadget Rp ein eout (perStep (atLeast lam) R'.T)
          (DCode.ofLinear Encin ((M : ℝ) / 2 ^ 32)) (DCode.ofLinear Encout ((M : ℝ) / 2 ^ 64))
          (detFamily R'.T det lam) {Rbar.evalFin (Rbar.act 0) (Rbar.act Rb.T)} →
      IsMending Rp ein eout (perStep (atLeast lam) R'.T)
          (DCode.ofLinear Encout ((M : ℝ) / 2 ^ 64))
          (detFamily R'.T det lam) {Rbar.evalFin (Rbar.act 0) (Rbar.act Rb.T)} →
      ∀ y : Fin P.nvars → ZMod 2,
        (P.m : ℝ) / Real.logb 2 P.m ^ (C * max 1 (1 / ε)) ≤ (P.m : ℝ) - (P.numSat y : ℝ) := by sorry

end AdvFaultPCP
