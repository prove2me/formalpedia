-- Prove2me | Theorems.hex_68.hex_d2.Thm_P2M_GlobalTheory_ArcQ_IntChg_appTop_to__e42b7fd085a7
-- name    : P2M_GlobalTheory_ArcQ_IntChg_appTop_to__e42b7fd085a7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:47:53.429063+00:00
-- url     : https://prove2.me/theorems/68d2a0b1-dfd2-5737-a85d-7d4990476674
-- title:
--   P2 M Global Theory Arc Q Int Chg app Top to  e42b7fd085a7: P2 M Global Theory Arc Q Int Chg app Top to  e42b7fd085a7
-- statement:
--   The P2 M Global Theory Arc Q Int Chg app Top to  e42b7fd085a7 construction uses the P2 M Global Theory Arc Q Int Chg app Top to  e42b7fd085a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IntegralOfFrChg.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/IntegralOfFrChg.lean#L49-L52

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrix
import Definitions.hex_62.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegralOfFrChg
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.IntChg
variable {X Y : Scheme.{0}}

theorem P2M_GlobalTheory_ArcQ_IntChg_appTop_to__e42b7fd085a7 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
    (spMap φ).appTop.hom (toΓ A a) = toΓ B (φ a) := by sorry

alias «GlobalTheory».«ArcQ».«IntChg».«appTop_toΓ» := P2M_GlobalTheory_ArcQ_IntChg_appTop_to__e42b7fd085a7
