-- Prove2me | Theorems.hex_59.hex_f5.Thm_GlobalTheory_RealMult_ModelValBaseChange_lieCorr_unique
-- name    : GlobalTheory.RealMult.ModelValBaseChange.lieCorr_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:51:03.800963+00:00
-- url     : https://prove2.me/theorems/59f55488-7e9e-59c2-90a9-54f8fb103a50
-- title:
--   Model Val Base Change: lie Corr unique
-- statement:
--   The Model Val Base Change construction uses the lie Corr unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsModelValBaseChange.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsModelValBaseChange.lean#L43-L48

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_9d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPModel
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_6f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelValBaseChange
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.ModelValBaseChange
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem GlobalTheory.RealMult.ModelValBaseChange.lieCorr_unique {σ : R →+* R'} {X : Obj F 𝔠 (Sp R)} {X' : Obj F 𝔠 (Sp R')} {φ : X'.A.left ⟶ X.A.left}
    (hp : X'.IsPullBy X (spMap σ) φ) {v : X.Lie} {w₁ w₂ : X'.Lie} (h₁ : Obj.LieCorr σ φ v w₁)
    (h₂ : Obj.LieCorr σ φ v w₂) : w₁ = w₂ := by sorry
