-- Prove2me | Theorems.hex_c9.hex_6f.Thm_P2M_Formalism_L2_S_Pv_AmpCell_one_mem_UW__5d03883750bd
-- name    : P2M_Formalism_L2_S_Pv_AmpCell_one_mem_UW__5d03883750bd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:56:46.716131+00:00
-- url     : https://prove2.me/theorems/c96f3cf1-89e7-576d-811c-bfd58bc333b0
-- title:
--   P2 M Formalism L2 S Pv Amp Cell one mem UW  5d03883750bd: P2 M Formalism L2 S Pv Amp Cell one mem UW  5d03883750bd
-- statement:
--   The P2 M Formalism L2 S Pv Amp Cell one mem UW  5d03883750bd construction uses the P2 M Formalism L2 S Pv Amp Cell one mem UW  5d03883750bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpCell.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpCell.lean#L17-L21

import Definitions.hex_62.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpRootCut
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_0f.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.AmpCell
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem P2M_Formalism_L2_S_Pv_AmpCell_one_mem_UW__5d03883750bd (z : Fin (2 * r + k + 1) → ℂ) :
    (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) ∈ UWset k r z := by sorry

alias «Formalism».«L2».«S».«Pv».«AmpCell».«one_mem_UW'» := P2M_Formalism_L2_S_Pv_AmpCell_one_mem_UW__5d03883750bd
