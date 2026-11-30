-- Prove2me | Theorems.hex_c0.hex_42.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_pperm_append
-- name    : Formalism.L2.SG.Pf.Carrier.WtDet.pperm_append
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:58:04.479561+00:00
-- url     : https://prove2.me/theorems/c04271b1-5bd1-4d88-a165-2243d54f68ad
-- title:
--   Wt Det: pperm append
-- statement:
--   The Wt Det construction uses the pperm append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormLeadMinorOne.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormLeadMinorOne.lean#L68-L79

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
variable {K : Type*} [Field K]
open Formalism.L2.SG.PtCell

theorem Formalism.L2.SG.Pf.Carrier.WtDet.pperm_append : ∀ (L1 L2 : List (K × ℕ)) (i : ℕ),
    pperm (L1 ++ L2) i = if i < (L1.map Prod.snd).sum then pperm L1 i else (L1.map Prod.snd).sum + pperm L2 (i - (L1.map Prod.snd).sum)
  := by sorry
