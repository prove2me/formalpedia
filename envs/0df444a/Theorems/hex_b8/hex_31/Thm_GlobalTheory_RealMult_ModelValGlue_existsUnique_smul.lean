-- Prove2me | Theorems.hex_b8.hex_31.Thm_GlobalTheory_RealMult_ModelValGlue_existsUnique_smul
-- name    : GlobalTheory.RealMult.ModelValGlue.existsUnique_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:22:00.420648+00:00
-- url     : https://prove2.me/theorems/b8311b42-02c5-5a1a-8329-50e64f713c15
-- title:
--   Model Val Glue: exists Unique smul
-- statement:
--   The Model Val Glue construction uses the exists Unique smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsModelVal.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsModelVal.lean#L76-L82

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_40.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitObj
import Definitions.hex_9d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDPModel
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_49.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRuleUnitObjOfCovers
import Definitions.hex_f9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNbhdDetGen
import Definitions.hex_f0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsModelVal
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.ModelValGlue
open GlobalTheory.RealMult.RuleDescend (detCorr_comp isPullBy_comp)
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}

theorem GlobalTheory.RealMult.ModelValGlue.existsUnique_smul {R : Type} [CommRing R] {X : Obj F 𝔠 (Sp R)} (δ δ' : X.DetGen) :
    ∃! u : R, δ'.1 = u • δ.1 := by sorry
