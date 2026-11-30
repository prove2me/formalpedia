-- Prove2me | Theorems.hex_c7.hex_fb.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_FA_append
-- name    : Formalism.L2.SG.Pf.Carrier.WtDet.FA_append
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:33:12.333418+00:00
-- url     : https://prove2.me/theorems/c7fb4577-8b73-5fb1-9e83-5c831dcd9a38
-- title:
--   Wt Det: FA append
-- statement:
--   The Wt Det construction uses the FA append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormLeadMinorOne.lean#L167-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormLeadMinorOne.lean#L167-L171

import Mathlib
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_a7.hex_dc.Def_Formalism_HermitianCurvature_StatementC
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_16.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormLeadMinorOne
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

theorem Formalism.L2.SG.Pf.Carrier.WtDet.FA_append (k r : ℕ) (GG : ℝ) : ∀ (L1 L2 : List (ℂ × ℕ)) (b : ℕ),
    FA k r GG b (L1 ++ L2) = FA k r GG b L1 * FA k r GG (b + (L1.map Prod.snd).sum) L2
  := by sorry
