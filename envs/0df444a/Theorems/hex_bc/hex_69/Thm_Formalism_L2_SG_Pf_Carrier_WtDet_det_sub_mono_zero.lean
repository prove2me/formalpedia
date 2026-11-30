-- Prove2me | Theorems.hex_bc.hex_69.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_det_sub_mono_zero
-- name    : Formalism.L2.SG.Pf.Carrier.WtDet.det_sub_mono_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:33:21.848259+00:00
-- url     : https://prove2.me/theorems/bc69ff8d-fe0d-5da1-a024-e6935069dd70
-- title:
--   Wt Det: det sub mono zero
-- statement:
--   The Wt Det construction uses the det sub mono zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormLeadMinorOne.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormLeadMinorOne.lean#L48-L60

import Mathlib
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_a7.hex_dc.Def_Formalism_HermitianCurvature_StatementC
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_16.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormLeadMinorOne
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.WtDet
variable {N : ℕ}

theorem Formalism.L2.SG.Pf.Carrier.WtDet.det_sub_mono_zero (π : Fin N → Fin N) (c : Fin N → ℂ) {l : ℕ} (hl : l ≤ N) (a0 : Fin N) (ha0 : a0.val < l)
    (hπ0 : l ≤ (π a0).val) :
    ((Formalism.L2.SG.PtCell.mono π c).submatrix (Fin.castLE hl) (Fin.castLE hl)).det = 0 := by sorry
