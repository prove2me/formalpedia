-- Prove2me | Theorems.hex_5d.hex_42.Thm_GlobalTheory_SWInt_exists_frame_hyp
-- name    : GlobalTheory.SWInt.exists_frame_hyp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:30:22.447272+00:00
-- url     : https://prove2.me/theorems/5d42b2b8-6eb2-513b-9726-1c20e726e7d9
-- title:
--   SWInt: exists frame hyp
-- statement:
--   The SWInt construction uses the exists frame hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsComplSpace.lean#L47-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsComplSpace.lean#L47-L78

import Mathlib
import Definitions.hex_7f.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetNeZeroOfIsWittBasis
import Definitions.hex_dd.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsField
import Definitions.hex_3f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthogonalSumAndHyperbolicSumSpaces
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsComplSpace
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_26.hex_d7.Thm_Formalism_FourierDecayAlt_Q_TInvW_coord
import Theorems.hex_ae.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_coord
import Theorems.hex_00.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_coord
import Theorems.hex_2e.hex_09.Thm_Formalism_L2_Th1_F_Cm1_coord
import Theorems.hex_1e.hex_75.Thm_GlobalTheory_HypAdapt_exists_frame_hyp
import Theorems.hex_a8.hex_a7.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_coord
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit GlobalTheory.SWLink
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SWInt

theorem GlobalTheory.SWInt.exists_frame_hyp (D : D7) (t : ℕ) : ∃ b : Module.Basis (Fin (t + t)) D.host.E (GlobalTheory.OrthSumSp.hypSp D t).V,
    ∀ i j, (GlobalTheory.OrthSumSp.hypSp D t).hT (b i) (b j) = -blk (0 : Matrix (Fin t) (Fin t) D.host.E) 1 1 0 i j := by sorry
