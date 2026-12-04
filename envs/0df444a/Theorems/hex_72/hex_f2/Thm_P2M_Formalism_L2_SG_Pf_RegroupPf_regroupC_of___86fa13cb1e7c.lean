-- Prove2me | Theorems.hex_72.hex_f2.Thm_P2M_Formalism_L2_SG_Pf_RegroupPf_regroupC_of___86fa13cb1e7c
-- name    : P2M_Formalism_L2_SG_Pf_RegroupPf_regroupC_of___86fa13cb1e7c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:47:11.745805+00:00
-- url     : https://prove2.me/theorems/72f23430-5fde-578e-b0fc-dda4bdeb9d97
-- title:
--   P2 M Formalism L2 SG Pf Regroup Pf regroup C of   86fa13cb1e7c: P2 M Formalism L2 SG Pf Regroup Pf regroup C of   86fa13cb1e7c
-- statement:
--   The P2 M Formalism L2 SG Pf Regroup Pf regroup C of   86fa13cb1e7c construction uses the P2 M Formalism L2 SG Pf Regroup Pf regroup C of   86fa13cb1e7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPf.lean#L666-L667
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPf.lean#L666-L667

import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Definitions.hex_61.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfUnfold
import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full

theorem P2M_Formalism_L2_SG_Pf_RegroupPf_regroupC_of___86fa13cb1e7c (hW : PhWellDefC) (hU : ColUniqC) (hC : ColCoverC) (h2 : SlabAbsC) (h3 : OrbitUnfoldC) :
    Formalism.L2.SG.Pf.Slab.RegroupC := by sorry

alias «Formalism».«L2».«SG».«Pf».«RegroupPf».«regroupC_of''» := P2M_Formalism_L2_SG_Pf_RegroupPf_regroupC_of___86fa13cb1e7c
