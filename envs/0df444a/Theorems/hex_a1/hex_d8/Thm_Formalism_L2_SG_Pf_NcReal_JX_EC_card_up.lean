-- Prove2me | Theorems.hex_a1.hex_d8.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_card_up
-- name    : Formalism.L2.SG.Pf.NcReal.JX.EC.card_up
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:28:16.972533+00:00
-- url     : https://prove2.me/theorems/a1d8bb3e-dae8-5907-a6a7-386edd4843ec
-- title:
--   EC: card up
-- statement:
--   The EC construction uses the card up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXECPfC.lean#L24-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXECPfC.lean#L24-L45

import Definitions.hex_54.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfB
import Definitions.hex_5a.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.EC
open Formalism.QuantumDeterminants WlocSk.NB
open Formalism.MainNotions.BridgeCSB (Fil lieN adjH adjH_apply dg)
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.NcReal.JX.EC.card_up : 2 * Fintype.card (UP r) + r = r * r := by sorry
