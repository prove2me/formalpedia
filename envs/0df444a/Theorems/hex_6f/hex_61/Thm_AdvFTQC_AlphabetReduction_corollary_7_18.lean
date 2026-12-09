-- Prove2me | Theorems.hex_6f.hex_61.Thm_AdvFTQC_AlphabetReduction_corollary_7_18
-- name    : AdvFTQC.AlphabetReduction.corollary_7_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T09:03:34.335624+00:00
-- url     : https://prove2.me/theorems/6f61dc3a-8036-5c7e-8dc6-4f9d7420fec5
-- title:
--   Corollary 7.18 — alphabet reduction from $q'=r^{2^{v'}}$ to $q=r^{2^v}$, $v=\lfloor(3/4+\epsilon)v'\rfloor$, with loss $2^{v-\xi\sqrt v}$ in $\lambda_{\rm run}$
-- statement:
--   For every $0<\epsilon<1/4$ there is $v_0=v_0(\epsilon)\ge1$, and there is an absolute constant $\xi\ge16$, such that the following holds.
--
--   Fix a prime power $r$, let $q'=r^{2^{v'}}$ for some $v'\ge v_0$, and let $v=\lfloor(3/4+\epsilon)v'\rfloor$ and $q=r^{2^v}$. For $\alpha\in\{\mathrm{in},\mathrm{out}\}$ and some $\lambda'_\alpha\ge0$, let $D'_\alpha=(C'_\alpha,\mathrm{Enc}'_\alpha,2^{[n'_\alpha]}|_{\ge\lambda'_\alpha})$ be an $[[n'_\alpha,k'_\alpha,d'_\alpha]]_{q'}$ decorated CSS non-subsystem code. For some $0\le\lambda'_{\rm run}\le\min\{\lambda'_{\rm in},\lambda'_{\rm out}\}$ (86), let $(\mathcal Q',2^{N'}|^{\sqcup T'}_{\ge\lambda'_{\rm run}},D'_{\rm in},D'_{\rm out})$ be a fault-tolerant gadget for a set $\bar{\mathcal O}'$ of superoperators on $q'$-dimensional qudits, using space $N'$, time $T'$ and gate set $\mathcal G$.
--
--   Then there is a code with encoding map $(C,\mathrm{Enc})$, depending only on $q'$ and with alphabet size $q$, such that the following holds. Let $\tilde\lambda_{\rm run}=2^{v-\xi\sqrt v}\lambda'_{\rm run}$ (87). There is a fault-tolerant gadget $(\tilde{\mathcal Q},2^{\tilde N}|^{\sqcup\tilde T}_{\ge\tilde\lambda_{\rm run}},\tilde D_{\rm in},\tilde D_{\rm out})$ on $q$-dimensional qudits for $\tilde{\bar{\mathcal O}}=(\phi^{-1})^{\sqcup k'_{\rm out}}\circ\bar{\mathcal O}'\circ\phi^{\sqcup k'_{\rm in}}$, where:
--   * $\tilde{\mathcal Q}$ uses space $|\tilde N|\le2^{v+O(\sqrt v)}|N'|$ and time $\tilde T\le2^{4\sqrt v}T'$;
--   * for $\alpha\in\{\mathrm{in},\mathrm{out}\}$, $\tilde D_\alpha=((C,\mathrm{Enc})\diamond(C'_\alpha,\mathrm{Enc}'_\alpha),2^{[\tilde n_\alpha]}|_{\ge\tilde\lambda_\alpha})$ is an $[[\tilde n_\alpha\le2^vn'_\alpha,\ \tilde k_\alpha=2^{v'-v}k'_\alpha\ge2^{(1/3-4\epsilon)v}k'_\alpha,\ \tilde d_\alpha\ge2^{v-8\sqrt v}d'_\alpha]]_q$ decorated code;
--   * $\tilde\lambda_{\rm in}\ge2^{v-16\sqrt v}\lambda'_{\rm in}$ and $\tilde\lambda_{\rm out}=2^v\lambda'_{\rm out}$ (88).
--
--   Differences from the source:
--   - reading: µ(u, n, d_1) and λ̄_run, η_min, λ_min of Theorem 6.1 with the absolute exponent η of Proposition 3.3 → every η > 0 with HasFillingBound η, quantified first; reason: Proposition 3.3 only asserts that some absolute η exists; quantifying over every admissible η specializes to it (as in missions III-V)
--   - reading: an absolute constant ξ ≥ 16 and the absolute O(√v) → ∃ ξ ≥ 16 and ∃ C > 0, after η and before ε; reason: 'absolute' means independent of ϵ and of every parameter (trap 8); only η of Proposition 3.3 precedes them
--   - reading: a code (C, Enc) which depends only on q' and has alphabet size q → ∃ finite type V and Cc : EncodedCode F V (Fin 2^{v'−v}) Empty, CSS non-subsystem with CSS encoding map, after F, F', r, v', v, ϕ and before the codes D'_α and the gadget; reason: the quantifier order expresses that the code does not depend on the gadget or the bad sets
--   - encoding: ϕ_{q,q'} : F_q^κ ≅ F_{q'} with κ = 2^{v'−v} → ∀ φ : (Fin (2^{v'−v}) → F) ≃ₗ[F] F', with [Algebra F F'], card F = r^{2^v}, card F' = r^{2^{v'}}; reason: Definition 7.3 (q' = q^{2^{v'−v}})
--   - reading: λ̃_in ≥ 2^{v−16√v} λ'_in → ∃ λ̃_in with 2^{v−16√v} λ'_in ≤ λ̃_in and D̃_in = (·, 2^{[ñ_in]}|_{≥λ̃_in}); reason: literal
--   - generalization: a fault-tolerant gadget Q̃ (built by Lemma 7.15 over G) → additionally Q̃.UsesGateSet IsGateG; reason: as in Lemma 7.15: the construction uses gate set G, and the recursion of Theorem 7.1 needs it
--   - encoding: [[ñ_α ≤ 2^v n'_α, k̃_α = 2^{v'−v} k'_α ≥ 2^{(1/3−4ϵ)v} k'_α, d̃_α ≥ 2^{v−8√v} d'_α]]_q → card (V'_α × V) ≤ 2^v card V'_α, dim = 2^{v'−v} |K'_α| and 2^{(1/3−4ϵ)v} |K'_α| ≤ dim, ofReal(2^{v−8√v}) · dist(D'_α) ≤ dist in ℝ≥0∞, IsNonSubsystem; reason: distances in ℕ∞ as in mission I
--   - encoding: a quantum circuit using space |N| and time T → existential finite qudit type N, postselection coordinates M, time T : ℕ and Q : Circuit F N I O M T with IsWellFormed; space is Fintype.card N; reason: Lean convention for 'there is a circuit' (as in missions I-V)
--   - encoding: D'_α a decorated CSS non-subsystem code (k' = 0, so "Γ is trivial", Definition 3.23, p. 27) → D'_in.Γ = {1} and D'_out.Γ = {1} (DecoratedCode with gauge register Empty); reason: Definition 3.23 makes Γ trivial for non-subsystem codes; the Lean structure carries a Γ field, which is fixed to the trivial {1} (Γ = ∅ would make the hypothesis on Q' vacuous)
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Corollary 7.18, p. 106

import Mathlib
import Definitions.hex_91.hex_72.Def_AdvFTQC_AlphabetReduction_SimCircuits
import Definitions.hex_4f.hex_94.Def_AdvFTQC_AlphabetReduction_Concatenation

open scoped BigOperators Matrix ENNReal

namespace AdvFTQC.AlphabetReduction

/-- **Corollary 7.18** (arXiv:2608.16857v2, p. 106). Let `η > 0` be an exponent for which
Proposition 3.3 holds. There are an absolute constant `ξ ≥ 16` and an absolute constant `C > 0` (for
the `O(√v)`) such that for every `0 < ϵ < 1/4` there is `v₀ = v₀(ϵ) ≥ 1` with the following property.
Fix a prime power `r`, let `q' = r^{2^{v'}}` for some `v' ≥ v₀`, `v = ⌊(3/4 + ϵ)v'⌋` and `q = r^{2^v}`
(`F = F_q ⊆ F' = F_{q'}`), and let `ϕ_{q,q'} : F_q^κ ≅ F_{q'}`, `κ = 2^{v'−v}`. Then there is a code
with encoding map `(C, Enc)` (a CSS non-subsystem code over `F_q` with CSS encoding map), which
depends only on `q'` (and `ϕ`), such that the following holds. For `α ∈ {in, out}` let
`D'_α = (C'_α, Enc'_α, 2^{[n'_α]}|_{≥λ'_α})`, `λ'_α ≥ 0`, be an `[[n'_α, k'_α, d'_α]]_{q'}` decorated CSS
non-subsystem code; for `0 ≤ λ'_run ≤ min{λ'_in, λ'_out}` (86) let `(Q', 2^{N'}|^{⊔T'}_{≥λ'_run}, D'_in,
D'_out)` be a fault-tolerant gadget for a set `Ō'` of superoperators on `q'`-dimensional qudits, using
space `N'`, time `T'` and gate set `G`. Let `λ̃_run = 2^{v−ξ√v} λ'_run` (87). Then there is a
fault-tolerant gadget `(Q̃, 2^{Ñ}|^{⊔T̃}_{≥λ̃_run}, D̃_in, D̃_out)` on `q`-dimensional qudits for
`Õ = (ϕ^{-1}_{q,q'})^{⊔k'_out} ∘ Ō' ∘ ϕ^{⊔k'_in}_{q,q'}`, where `Q̃` is a quantum circuit using gate set
`G`, space `|Ñ| ≤ 2^{v + C√v} |N'|` and time `T̃ ≤ 2^{4√v} T'`, and for `α ∈ {in, out}` the
`[[ñ_α ≤ 2^v n'_α, k̃_α = 2^{v'−v} k'_α ≥ 2^{(1/3−4ϵ)v} k'_α, d̃_α ≥ 2^{v−8√v} d'_α]]_q` decorated CSS
non-subsystem code is `D̃_α = ((C, Enc) ⋄ (C'_α, Enc'_α), 2^{[ñ_α]}|_{≥λ̃_α})` with
`λ̃_in ≥ 2^{v−16√v} λ'_in` and `λ̃_out = 2^v λ'_out` (88).
The outer codes `D'_α` are non-subsystem, so their allowed gauge states are trivial, `Γ = {1}`
(Definition 3.23: "If k′ = 0, then Γ is trivial"). -/
theorem corollary_7_18 : ∀ (η : ℝ), 0 < η → HasFillingBound η →
    ∃ ξ : ℝ, 16 ≤ ξ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∃ v₀ : ℕ, 1 ≤ v₀ ∧
    ∀ {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F'] [DecidableEq F']
      [Algebra F F'] (r : ℕ), IsPrimePow r →
    ∀ (v' : ℕ), v₀ ≤ v' → Fintype.card F' = r ^ 2 ^ v' →
    ∀ (v : ℕ), v = ⌊(3 / 4 + ε) * (v' : ℝ)⌋₊ → Fintype.card F = r ^ 2 ^ v →
    ∀ (φ : (Fin (2 ^ (v' - v)) → F) ≃ₗ[F] F'),
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (Cc : EncodedCode F V (Fin (2 ^ (v' - v))) Empty),
      Cc.toCSSCode.IsNonSubsystem ∧ Cc.IsCSSEncoding ∧
    ∀ (V'in K'in V'out K'out : Type) [Fintype V'in] [DecidableEq V'in] [Fintype K'in]
      [DecidableEq K'in] [Fintype V'out] [DecidableEq V'out] [Fintype K'out] [DecidableEq K'out]
      (D'in : DecoratedCode F' V'in K'in Empty) (D'out : DecoratedCode F' V'out K'out Empty)
      (lam'in lam'out : ℝ), 0 ≤ lam'in → 0 ≤ lam'out →
      D'in.E = atLeast (allSubsets V'in) lam'in → D'out.E = atLeast (allSubsets V'out) lam'out →
      D'in.toCSSCode.IsNonSubsystem → D'out.toCSSCode.IsNonSubsystem →
      D'in.Γ = {1} → D'out.Γ = {1} →
    ∀ (lam'run : ℝ), 0 ≤ lam'run → lam'run ≤ min lam'in lam'out →
    ∀ (N' : Type) [Fintype N'] [DecidableEq N'] (M' : Type) (T' : ℕ)
      (Q' : Circuit F' N' V'in V'out M' T') (Ob' : Set (AdvFTQC.Gadgets.SupOp F' K'in K'out)),
      Q'.UsesGateSet IsGateG →
      IsFTGadget Q' (badPow (atLeast (allSubsets N') lam'run) T') D'in D'out Ob' →
    ∃ (Nt : Type) (_ : Fintype Nt) (_ : DecidableEq Nt) (Mt : Type) (Tt : ℕ)
      (Qt : Circuit F Nt (V'in × V) (V'out × V) Mt Tt),
      Qt.UsesGateSet IsGateG ∧
      (Fintype.card Nt : ℝ) ≤ (2 : ℝ) ^ ((v : ℝ) + C * Real.sqrt v) * Fintype.card N' ∧
      (Tt : ℝ) ≤ (2 : ℝ) ^ (4 * Real.sqrt v) * T' ∧
      Fintype.card (V'in × V) ≤ 2 ^ v * Fintype.card V'in ∧
      Fintype.card (V'out × V) ≤ 2 ^ v * Fintype.card V'out ∧
      (concatCode Cc D'in.toEncodedCode φ).toCSSCode.IsNonSubsystem ∧
      (concatCode Cc D'out.toEncodedCode φ).toCSSCode.IsNonSubsystem ∧
      (concatCode Cc D'in.toEncodedCode φ).toCSSCode.dim = 2 ^ (v' - v) * Fintype.card K'in ∧
      (concatCode Cc D'out.toEncodedCode φ).toCSSCode.dim = 2 ^ (v' - v) * Fintype.card K'out ∧
      (2 : ℝ) ^ ((1 / 3 - 4 * ε) * v) * Fintype.card K'in ≤
        ((concatCode Cc D'in.toEncodedCode φ).toCSSCode.dim : ℝ) ∧
      (2 : ℝ) ^ ((1 / 3 - 4 * ε) * v) * Fintype.card K'out ≤
        ((concatCode Cc D'out.toEncodedCode φ).toCSSCode.dim : ℝ) ∧
      ENNReal.ofReal ((2 : ℝ) ^ ((v : ℝ) - 8 * Real.sqrt v)) * ((D'in.toCSSCode.dist : ℕ∞) : ℝ≥0∞) ≤
        (((concatCode Cc D'in.toEncodedCode φ).toCSSCode.dist : ℕ∞) : ℝ≥0∞) ∧
      ENNReal.ofReal ((2 : ℝ) ^ ((v : ℝ) - 8 * Real.sqrt v)) * ((D'out.toCSSCode.dist : ℕ∞) : ℝ≥0∞) ≤
        (((concatCode Cc D'out.toEncodedCode φ).toCSSCode.dist : ℕ∞) : ℝ≥0∞) ∧
      ∃ lamTilIn : ℝ, (2 : ℝ) ^ ((v : ℝ) - 16 * Real.sqrt v) * lam'in ≤ lamTilIn ∧
        IsFTGadget Qt
          (badPow (atLeast (allSubsets Nt) ((2 : ℝ) ^ ((v : ℝ) - ξ * Real.sqrt v) * lam'run)) Tt)
          ⟨concatCode Cc D'in.toEncodedCode φ, {1}, atLeast (allSubsets _) lamTilIn⟩
          ⟨concatCode Cc D'out.toEncodedCode φ, {1}, atLeast (allSubsets _) (2 ^ v * lam'out)⟩
          {O | ∃ O' ∈ Ob', O = conjOp (phiLabelsProd K'in φ) (phiLabelsProd K'out φ) O'} := by sorry

end AdvFTQC.AlphabetReduction
