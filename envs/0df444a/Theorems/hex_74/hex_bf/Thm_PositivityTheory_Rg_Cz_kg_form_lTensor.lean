-- Prove2me | Theorems.hex_74.hex_bf.Thm_PositivityTheory_Rg_Cz_kg_form_lTensor
-- name    : PositivityTheory.Rg.Cz.kg_form_lTensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:12:50.419122+00:00
-- url     : https://prove2.me/theorems/74bfe9ac-29fb-5f33-a851-29c105474135
-- title:
--   Cz: kg form l Tensor
-- statement:
--   The Cz construction uses the kg form l Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/KugaGluing/KgFormRTensor.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/KugaGluing/KgFormRTensor.lean#L27-L39

import Mathlib
import Definitions.hex_ce.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgFormRTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ}
  (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (B : (V ⊗[ℂ] (Fin d → ℂ)) →ₗ[ℂ] (V ⊗[ℂ] (Fin d → ℂ)) →ₗ⋆[ℂ] ℂ)

theorem PositivityTheory.Rg.Cz.kg_form_lTensor (hB : ∀ φ ψ v w, B (φ ⊗ₜ v) (ψ ⊗ₜ w) = H ψ φ * (star w ⬝ᵥ v))
    (D : Matrix (Fin d) (Fin d) ℂ) (hD : Dᴴ = D) (x y : V ⊗[ℂ] (Fin d → ℂ)) :
    B ((Matrix.toLin' D).lTensor V x) y = B x ((Matrix.toLin' D).lTensor V y) := by sorry
