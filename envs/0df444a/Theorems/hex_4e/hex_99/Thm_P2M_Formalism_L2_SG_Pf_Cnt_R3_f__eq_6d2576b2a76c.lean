-- Prove2me | Theorems.hex_4e.hex_99.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R3_f__eq_6d2576b2a76c
-- name    : P2M_Formalism_L2_SG_Pf_Cnt_R3_f__eq_6d2576b2a76c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:21.205744+00:00
-- url     : https://prove2.me/theorems/4e9980e3-c9e4-503f-9feb-2f0126099ba9
-- title:
--   P2 M Formalism L2 SG Pf Cnt R3 f  eq 6d2576b2a76c: P2 M Formalism L2 SG Pf Cnt R3 f  eq 6d2576b2a76c
-- statement:
--   The P2 M Formalism L2 SG Pf Cnt R3 f  eq 6d2576b2a76c construction uses the P2 M Formalism L2 SG Pf Cnt R3 f  eq 6d2576b2a76c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SecondFlagXsLeBigBlock.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SecondFlagXsLeBigBlock.lean#L21-L23

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7) {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')

theorem P2M_Formalism_L2_SG_Pf_Cnt_R3_f__eq_6d2576b2a76c (b : Fin (D.R.rS + 1)) : F'.fl.fvec b = F0.fvec b +
    ((gS D : ℕ) : D.host.E) • ((((gS D : ℕ) : D.host.E))⁻¹ • (F'.fl.fvec b - F0.fvec b)) := by sorry

alias «Formalism».«L2».«SG».«Pf».«Cnt».«R3».«f'_eq» := P2M_Formalism_L2_SG_Pf_Cnt_R3_f__eq_6d2576b2a76c
