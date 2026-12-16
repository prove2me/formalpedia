-- Prove2me | Theorems.hex_92.hex_a7.Thm_GlobalTheory_RealMult_QUniq_agreeAt_of_one
-- name    : GlobalTheory.RealMult.QUniq.agreeAt_of_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:49:54.183673+00:00
-- url     : https://prove2.me/theorems/92a7688d-aa18-53fc-9dfd-504a2f808da2
-- title:
--   QUniq: agree At of one
-- statement:
--   The QUniq construction uses the agree At of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RuleEqOfAgreeRapoportOfLevel.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RuleEqOfAgreeRapoportOfLevel.lean#L108-L112

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_e6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RTensorEqZeroOfRestrictAffineInf
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefSpecMap
import Definitions.hex_43.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSectionOfCoefficientSpecStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantGeneratorLocallyExistsStatement
import Definitions.hex_b9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientSpecRestrictionCompatibleStatement
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RuleEqOfAgreeRapoportOfLevel
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.QUniq
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R₀ : Type} [CommRing R₀] {k : ℕ}

theorem GlobalTheory.RealMult.QUniq.agreeAt_of_one (r s : Rule (trivialObjectCondition 𝔠) R₀ k) {R : Type} [CommRing R] [Algebra R₀ R] (X : Obj F 𝔠 (Sp R))
    (δ₀ : X.DetGen) (h : r.val R X trivial δ₀ = s.val R X trivial δ₀) : r.AgreeAt s X := by sorry
