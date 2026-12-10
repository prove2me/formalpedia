-- Prove2me | Theorems.hex_9f.hex_84.Thm_GlobalTheory_HorFrame_fst_dualMap
-- name    : GlobalTheory.HorFrame.fst_dualMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T06:42:40.005782+00:00
-- url     : https://prove2.me/theorems/9f846c5d-474d-57d8-9250-045381892a23
-- title:
--   Hor Frame: fst dual Map
-- statement:
--   The Hor Frame construction uses the fst dual Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeDeRhamOnModificationOfFlagCover.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeDeRhamOnModificationOfFlagCover.lean#L54-L55

import Mathlib
import Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSIffKsRel
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualNumberEq
import Definitions.hex_fe.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerMatrixFirstOrderDeformationStatement
import Definitions.hex_3e.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineCoverWithDualNumberDerivationsStatement
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerTangentVectorsLiftStatement
import Definitions.hex_3c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomDualNumberSndEqZeroStatement
import Definitions.hex_1a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberDeformationExtendsAwayStatement
import Definitions.hex_45.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartFrameDeformationOfDerivationCombinatiStatement
import Definitions.hex_0c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenKodairaSpencerLeftInverseStatement
import Definitions.hex_4d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeDeRhamOnModificationOfFlagCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.TangentOrigin
open GlobalTheory.FlagMod GlobalTheory.TopForm
open GlobalTheory.FlagTan (dimFlag psiSet TIx HIx VIx IsTanFrame IsDef IsVert KSIso kap)
open GlobalTheory.AllWt (exOf)
open scoped Classical
open GlobalTheory GlobalTheory.HorFrame

theorem GlobalTheory.HorFrame.fst_dualMap {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (x : DualNumber S) :
    (dualMap φ x).fst = φ x.fst := by sorry
