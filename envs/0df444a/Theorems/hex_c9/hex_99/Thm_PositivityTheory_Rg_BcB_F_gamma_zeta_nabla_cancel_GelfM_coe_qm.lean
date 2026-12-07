-- Prove2me | Theorems.hex_c9.hex_99.Thm_PositivityTheory_Rg_BcB_F_gamma_zeta_nabla_cancel_GelfM_coe_qm
-- name    : PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM.coe_qm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:02:43.186172+00:00
-- url     : https://prove2.me/theorems/c999d8c7-15b5-55e9-967d-126dda1245f5
-- title:
--   Gelf M: coe qm
-- statement:
--   The Gelf M construction uses the coe qm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/DetGelfandMatrixEq.lean#L174-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/DetGelfandMatrixEq.lean#L174-L180

import Definitions.hex_86.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GammaZetaNablaCancel
import Definitions.hex_05.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_DetGelfandMatrixEq
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel
open PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM
open PowerSeries
variable {n : ℕ}

theorem PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM.coe_qm (S : Multiset ℂ) :
    Polynomial.coeToPowerSeries.ringHom (GelfH.qm S) = (S.map fun c => 1 - PowerSeries.C c * PowerSeries.X).prod := by sorry
