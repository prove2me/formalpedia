-- Prove2me | Theorems.hex_b5.hex_7e.Thm_GlobalTheory_BallGram_comb_injective
-- name    : GlobalTheory.BallGram.comb_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:46:55.536895+00:00
-- url     : https://prove2.me/theorems/b57e2aef-e8be-513b-9814-022a37b531a5
-- title:
--   Ball Gram: comb injective
-- statement:
--   The Ball Gram construction uses the comb injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCardSupNormBallLeGramDet.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCardSupNormBallLeGramDet.lean#L42-L44

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_b5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramIsHermitianL2EqDoubleSum
import Definitions.hex_aa.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPartPosDefLogDetBoundOfConjugateComparableStatement
import Definitions.hex_cb.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLatticePointsQuadraticBallEstimateStatement
import Definitions.hex_f5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveSectionValueUnitFrameStatement
import Definitions.hex_cf.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueUnitFrameConjPointEqPhaseConjStatement
import Definitions.hex_f6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosDefL2LeSupOfLinIndepStatement
import Definitions.hex_b0.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCardSupNormBallLeGramDet
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7c.hex_2c.Thm_GlobalTheory_EpsThick_comb_injective
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_7c.hex_e8.Thm_GlobalTheory_Reg_VecEig_comb_injective
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_4e.hex_c0.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__comb_d2b71234ad24

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BallGram

theorem GlobalTheory.BallGram.comb_injective {K : Type} [AddCommGroup K] {r : ℕ} (f : Fin r → K) (hf : LinearIndependent ℤ f) :
    Function.Injective (comb f) := by sorry
