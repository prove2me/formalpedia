-- Prove2me | Theorems.hex_af.hex_f0.Thm_ChainMapGadgets_lemma_2_1
-- name    : ChainMapGadgets.lemma_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:27:40.550099+00:00
-- url     : https://prove2.me/theorems/aff0eb4e-c29b-5267-8e64-e6d6711eba2b
-- title:
--   Lemma 2.1 — a chain map induces a well-defined linear map $H_1(B)\to H_1(A)$, $[v]\mapsto[\gamma_1v]$
-- statement:
--   Let $A$, $B$ be CSS codes and $(\gamma_2,\gamma_1,\gamma_0)\in\mathrm{Hom}_{\mathrm{Ch}}(B,A)$ a chain map. Then $\gamma_1$ maps cycles of $B$ to cycles of $A$ and boundaries of $B$ to boundaries of $A$, and there is a linear map $\gamma_\star:H_1(B)\to H_1(A)$, $H_1=\ker\partial_1/\operatorname{im}\partial_2$, with $\gamma_\star[v]=[\gamma_1v]$ for every cycle $v$ of $B$ (Eq. (7)).
--
--   Differences from the source:
--   - encoding: "induces a well-defined linear map $[v]\mapsto[\gamma_1v]$" → the two well-definedness facts (cycles to cycles, boundaries to boundaries) as explicit clauses, plus a linear map $H_1(B)\to H_1(A)$ with $\gamma_\star[v]=[\gamma_1v]$; $H_1$ as the quotient of the cycle submodule by the boundaries; reason: the two facts are what "well-defined" asserts (the paper's proof); the clause about cycles is also needed to write $[\gamma_1v]$
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Lemma 2.1, p. 4

import Mathlib
import Definitions.hex_fa.hex_b5.Def_ChainMapGadgets_ChainMap

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- **Lemma 2.1** (arXiv:2607.02482v1, Lemma 2.1, p. 4). Any chain map
`γ = (γ₂, γ₁, γ₀) : B• → A•` induces a well-defined linear map `γ⋆ : H₁(B) → H₁(A)`,
`[v] ↦ [γ₁ v]`, where `H₁ = ker ∂₁ / im ∂₂` (`∂₁ = H_X`, `∂₂ = H_Zᵀ`).

The conclusion states both well-definedness ingredients of the proof (cycles go to cycles,
boundaries go to boundaries) and the existence of the linear map `γ⋆` with
`γ⋆ [v] = [γ₁ v]` for every cycle `v`. -/
theorem lemma_2_1 (A B : CSSCode) (γ2 : Matrix (Fin A.rZ) (Fin B.rZ) (ZMod 2))
    (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) (γ0 : Matrix (Fin A.rX) (Fin B.rX) (ZMod 2))
    (hγ : (γ2, γ1, γ0) ∈ HomCh B A) :
    (∀ v ∈ B.cycles, γ1 *ᵥ v ∈ A.cycles) ∧
      (∀ v ∈ B.boundaries, γ1 *ᵥ v ∈ A.boundaries) ∧
      ∃ f : B.H1 →ₗ[ZMod 2] A.H1,
        ∀ (v : Fin B.n → ZMod 2) (hv : v ∈ B.cycles) (hw : γ1 *ᵥ v ∈ A.cycles),
          f (Submodule.Quotient.mk ⟨v, hv⟩) = Submodule.Quotient.mk ⟨γ1 *ᵥ v, hw⟩ := by sorry

end ChainMapGadgets
