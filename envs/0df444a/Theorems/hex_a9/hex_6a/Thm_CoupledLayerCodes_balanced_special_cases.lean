-- Prove2me | Theorems.hex_a9.hex_6a.Thm_CoupledLayerCodes_balanced_special_cases
-- name    : CoupledLayerCodes.balanced_special_cases
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:56.806484+00:00
-- url     : https://prove2.me/theorems/a96a3668-8cea-5ede-be2d-e0b7ab2c2cd5
-- title:
--   The balanced product and the e − m balanced product are balanced coupled-layer codes
-- statement:
--   Take two CSS codes, $\mathcal H=\mathrm{CSS}_1$ and $\mathcal F=\mathrm{CSS}_2$, with a right and a left action of $G$ whose unitary part is trivial or the Hadamard $h$ (an e − m symmetry; $U_g=\mathrm{id}$ for all $g$ is the case of a free permutation action), representatives $\tilde a_2,\tilde b_2,\tilde q_2$ of $G\backslash A_2$, $G\backslash B_2$, $G\backslash Q_2$, single-Pauli excitations $\{e^{(\tilde a_2)}\}=\{X_{q_1}\}$, $\{e^{(\tilde b_2)}\}=\{Z_{q_1}\}$, and $\Gamma^{(\tilde a_2)}$ ($\Gamma^{(\tilde b_2)}$) the gauging map of all X (Z) symmetries of $\mathrm{CSS}_1$: $\Gamma(X_{q_1})=\prod_{b_1\ni q_1}X_{b_1}$, $\Gamma(b_1)=Z_{b_1}$, $\Gamma(a_1)=1$ (and dually). Then these are valid balanced coupled-layer data and, identifying the auxiliary qubit $x$ of $\tilde f$ with $x\otimes\tilde f$,
--   $$A(X_{q_1},\tilde a_2)=\alpha(q_1,\tilde a_2),\quad A(Z_{q_1},\tilde b_2)=\beta(q_1,\tilde b_2),\quad B(a_1,\tilde q_2)=\xi(a_1,\tilde q_2),\quad B(b_1,\tilde q_2)=\zeta(b_1,\tilde q_2),$$
--   the terms of the coupled-layer construction of Sec. VI A: for $U_g=\mathrm{id}$ the balanced product, in general the e − m balanced product is recovered.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - encoding: CSS codes A → Q → B with their X- and Z-stabilizers, tensor products, duals and doubles of chain complexes → CellCx C: one type of cells with degree −1 (X-stabilizer), 0 (qubit), +1 (Z-stabilizer), coboundary cob and boundary bd; tensor product on C₁ × C₂ (degree ±2 cells are not part of the code); reason: a based three-term complex is the same data; one cell type lets an e − m action exchange X- and Z-stabilizers
--   - reading: representatives of G\A₂, G\B₂, G\Q₂ chosen separately; excitations X_{q₁} for q₁ ∈ Q₁ → one representative map on all cells of CSS₂; single-Pauli excitations indexed by all cells of CSS₁ (those on stabilizer cells are never used in the identities); reason: the same representatives; the identities are stated for qubit cells q₁
--   - reading: the balanced product "when the action is free" (U_g = id) and the e − m balanced product, as two reductions → one statement for an arbitrary γ : G → ℤ₂ (U_g = h^{γ(g)}), with the Sec. VI A terms as the target; reason: γ ≡ 0 is the balanced product case, whose Sec. VI A terms are the balanced-product terms α, β, ξ, ζ of p. 26
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Balanced and e − m balanced products as special cases (Sec. VII), p. 26

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

namespace CoupledLayerCodes

/-- **Balanced and e − m balanced products as special cases** (arXiv:2608.10069v1, Sec. VII,
p. 26). Take `ℋ = CSS₁`, `ℱ = CSS₂` with an e − m symmetry (unitary part trivial or `h`;
`U_g = id` throughout gives the usual balanced product with `G` acting by free permutations),
representatives of the qubits and stabilizers of `CSS₂`, single-Pauli excitations
`e(ã₂) = X_{q₁}`, `e(b̃₂) = Z_{q₁}`, and `Γ^{(ã₂)}` (`Γ^{(b̃₂)}`) the gauging maps of all X (Z)
symmetries of `CSS₁`. Then the data are valid balanced coupled-layer data and
`A(X_{q₁}, ã₂) = α(q₁, ã₂)`, `A(Z_{q₁}, b̃₂) = β(q₁, b̃₂)`, `B(a₁, q̃₂) = ξ(a₁, q̃₂)`,
`B(b₁, q̃₂) = ζ(b₁, q̃₂)` (Sec. VI A), under the identification of an auxiliary qubit `x` of `f̃` with
`x ⊗ f̃`: the balanced product and the e − m balanced product are recovered. -/
theorem balanced_special_cases {G C1 C2 : Type} [Group G] (K1 : CellCx C1) (K2 : CellCx C2)
    (act1 : C1 → G → C1) (act2 : G → C2 → C2) (γ : G →* Multiplicative (ZMod 2))
    (rep2 : C2 → C2) (elt2 : C2 → G)
    (hK1 : K1.IsValid) (hK2 : K2.IsValid) (h1 : IsEmSymR K1 act1 γ) (h2 : IsEmSymL K2 act2 γ)
    (hsec : IsLeftSection act2 rep2 elt2) :
    (emToBCL K1 K2 act1 act2 γ rep2 elt2).IsValid ∧
    (∀ (q1 : C1) (s : C2), K1.deg q1 = 0 → rep2 s = s → K2.deg s = -1 →
      relabel (emBCLQubitMap K1 K2 act1 act2 γ rep2 elt2) ((emToBCL K1 K2 act1 act2 γ rep2 elt2).A s q1) =
        emAlpha K1 K2 act1 γ rep2 elt2 q1 s) ∧
    (∀ (q1 : C1) (s : C2), K1.deg q1 = 0 → rep2 s = s → K2.deg s = 1 →
      relabel (emBCLQubitMap K1 K2 act1 act2 γ rep2 elt2) ((emToBCL K1 K2 act1 act2 γ rep2 elt2).A s q1) =
        emBeta K1 K2 act1 γ rep2 elt2 q1 s) ∧
    (∀ a1 q2, K1.deg a1 = -1 → K2.deg q2 = 0 → rep2 q2 = q2 →
      relabel (emBCLQubitMap K1 K2 act1 act2 γ rep2 elt2) ((emToBCL K1 K2 act1 act2 γ rep2 elt2).B a1 q2) =
        emXi K1 K2 act1 γ rep2 elt2 a1 q2) ∧
    (∀ b1 q2, K1.deg b1 = 1 → K2.deg q2 = 0 → rep2 q2 = q2 →
      relabel (emBCLQubitMap K1 K2 act1 act2 γ rep2 elt2) ((emToBCL K1 K2 act1 act2 γ rep2 elt2).B b1 q2) =
        emZeta K1 K2 act1 γ rep2 elt2 b1 q2) := by sorry

end CoupledLayerCodes
