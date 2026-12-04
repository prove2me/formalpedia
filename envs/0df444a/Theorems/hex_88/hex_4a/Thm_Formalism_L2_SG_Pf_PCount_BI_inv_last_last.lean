-- Prove2me | Theorems.hex_88.hex_4a.Thm_Formalism_L2_SG_Pf_PCount_BI_inv_last_last
-- name    : Formalism.L2.SG.Pf.PCount.BI.inv_last_last
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:11:33.159362+00:00
-- url     : https://prove2.me/theorems/884adfde-a948-500d-b80c-7a1cf355fecd
-- title:
--   BI: inv last last
-- statement:
--   The BI construction uses the inv last last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PcBridgeB.lean#L47-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PcBridgeB.lean#L47-L53

import Mathlib
import Definitions.hex_a6.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeA
import Definitions.hex_42.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfIso
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.PCount.BI
open Matrix
variable {E : Type} [CommRing E] {m : ℕ} (Zm : Matrix (Fin (m + 1)) (Fin (m + 1)) E)

theorem Formalism.L2.SG.Pf.PCount.BI.inv_last_last (hZ : IsUnit Zm.det) :
    Zm⁻¹ (Fin.last m) (Fin.last m) = Ring.inverse Zm.det * (hd Zm).det := by sorry
