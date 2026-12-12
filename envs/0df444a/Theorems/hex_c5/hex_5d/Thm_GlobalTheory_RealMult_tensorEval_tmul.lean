-- Prove2me | Theorems.hex_c5.hex_5d.Thm_GlobalTheory_RealMult_tensorEval_tmul
-- name    : GlobalTheory.RealMult.tensorEval_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:14:18.866891+00:00
-- url     : https://prove2.me/theorems/c55d8dce-27db-5a28-965c-b9476cea2d91
-- title:
--   Real Mult: tensor Eval tmul
-- statement:
--   The Real Mult construction uses the tensor Eval tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDPModel.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDPModel.lean#L24-L25

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_9d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}

theorem GlobalTheory.RealMult.tensorEval_tmul {R₀ A R : Type} [CommRing R₀] [CommRing A] [CommRing R] [Algebra R₀ R]
    (ψ : A →+* R) (r : R₀) (a : A) : tensorEval ψ (r ⊗ₜ a) = algebraMap R₀ R r * ψ a := by sorry

attribute [defeq] GlobalTheory.RealMult.tensorEval_tmul
