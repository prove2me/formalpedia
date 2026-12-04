-- Prove2me | Theorems.hex_a5.hex_a9.Thm_GlobalTheory_PMon_exists_log_tilt_BdR
-- name    : GlobalTheory.PMon.exists_log_tilt_BdR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:37:29.988812+00:00
-- url     : https://prove2.me/theorems/a5a95c8b-8e3c-5c00-8a9a-d88ef1e9481d
-- title:
--   PMon: exists log tilt Bd R
-- statement:
--   The PMon construction uses the exists log tilt Bd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLogTiltKummerCoboundaryBdR.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLogTiltKummerCoboundaryBdR.lean#L17-L39

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_1d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerPEqSpanBetaStatement
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLogOnePlusKerThetaDeRhamPlusStatement
import Definitions.hex_0a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisLogTeichmullerRatioEqAddKummerStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_05.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLogTiltKummerCoboundaryBdR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.exists_log_tilt_BdR : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI),
    ∃ u : P.R.BdR, ∀ g : GQ l, P.actQdR g u = u + P.ιB ((kummer P g : ℚ_[l]) • P.tB) := by sorry
