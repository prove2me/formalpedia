-- Prove2me | Theorems.hex_50.hex_e3.Thm_P2M_GlobalTheory_T_exists_apply_ne_origin__230661a19e80
-- name    : P2M_GlobalTheory_T_exists_apply_ne_origin__230661a19e80
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:32:47.427734+00:00
-- url     : https://prove2.me/theorems/50e3743a-3a20-5ceb-b8b5-d17cda6cdebe
-- title:
--   P2 M Global Theory T exists apply ne origin  230661a19e80: P2 M Global Theory T exists apply ne origin  230661a19e80
-- statement:
--   The P2 M Global Theory T exists apply ne origin  230661a19e80 construction uses the P2 M Global Theory T exists apply ne origin  230661a19e80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApplyNeOriginStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsApplyNeOriginStatement.lean#L12-L13

import Mathlib
import Definitions.hex_68.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApplyNeOrigin
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApplyNeOriginStatement
import Theorems.hex_c1.hex_72.Thm_GlobalTheory_ThetaFn_IsPullConst_origin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_apply_ne_origin__230661a19e80 : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B), f ≠ 0 → ∃ a : A.X.left, f.hom.left a ≠ B.origin := by sorry

alias «GlobalTheory».«T».«exists_apply_ne_origin'» := P2M_GlobalTheory_T_exists_apply_ne_origin__230661a19e80
