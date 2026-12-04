-- Prove2me | Theorems.hex_53.hex_45.Thm_P2M_Formalism_L2_SG_Pf_CountAb__k_id_a61fe03f3b25
-- name    : P2M_Formalism_L2_SG_Pf_CountAb__k_id_a61fe03f3b25
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:48.960848+00:00
-- url     : https://prove2.me/theorems/5345bbfe-cdd1-52e1-ab83-c8b40374d386
-- title:
--   P2 M Formalism L2 SG Pf Count Ab  k id a61fe03f3b25: P2 M Formalism L2 SG Pf Count Ab  k id a61fe03f3b25
-- statement:
--   The P2 M Formalism L2 SG Pf Count Ab  k id a61fe03f3b25 construction uses the P2 M Formalism L2 SG Pf Count Ab  k id a61fe03f3b25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CellRelIff.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CellRelIff.lean#L20-L24

import Mathlib
import Definitions.hex_f4.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ToCellSurj
import Definitions.hex_11.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CellRelIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CountAb
variable {G 𝒳 : Type} [Group G] [MulAction G 𝒳]
variable (W : 𝒳) (S N' K : Subgroup G) (π : G →* G) (g : G)

theorem P2M_Formalism_L2_SG_Pf_CountAb__k_id_a61fe03f3b25 (hD : Data W S N' K π) (a : Ak S K) : πk W S N' K π hD a = a := by sorry

alias «Formalism».«L2».«SG».«Pf».«CountAb».«πk_id» := P2M_Formalism_L2_SG_Pf_CountAb__k_id_a61fe03f3b25
