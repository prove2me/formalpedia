-- Prove2me | Theorems.hex_c9.hex_74.Thm_GlobalTheory_PerRedTw_nfAll_zero_tw
-- name    : GlobalTheory.PerRedTw.nfAll_zero_tw
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:26:45.256515+00:00
-- url     : https://prove2.me/theorems/c974d9a6-8870-51d6-b7e7-aa0f7d1e20af
-- title:
--   Per Red Tw: nf All zero tw
-- statement:
--   The Per Red Tw construction uses the nf All zero tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedPeriodDecompositionOfClasswiseTwistedPair.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedPeriodDecompositionOfClasswiseTwistedPair.lean#L56-L57

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_76.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrRep
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fb.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGuard
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_d9.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPeriodDecompositionOfClasswiseTwistedPair
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PerRedTw
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.L2.Forms Matrix NumberField
open scoped BigOperators

theorem GlobalTheory.PerRedTw.nfAll_zero_tw {D : D7} (n : ℕ) (lam : D.what₂.Tau → DomWeight n) : nfAll lam 0 0 = 0 := by sorry
