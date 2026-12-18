-- Prove2me | Theorems.hex_c4.hex_3e.Thm_GlobalTheory_CloseReg_closeSt
-- name    : GlobalTheory.CloseReg.closeSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:04:56.842119+00:00
-- url     : https://prove2.me/theorems/c43ec574-fe9f-5836-9904-fa27f1634a28
-- title:
--   Close Reg: close St
-- statement:
--   The Close Reg construction uses the close St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosenessStatement.lean#L166-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosenessStatement.lean#L166-L199

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogPowerSqrtLeCubeRootStatement
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerBallIntegralBoundStatement
import Definitions.hex_0a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartCompactCoverBoundsStatement
import Definitions.hex_df.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosenessStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.CxPts GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.CloseReg

theorem GlobalTheory.CloseReg.closeSt : Hypotheses2 → HypothesesH → KernelSt → GradSt → CloseSt := by sorry
