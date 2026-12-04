-- Prove2me | Theorems.hex_88.hex_08.Thm_P2M_Formalism_L2_SG_Pf_CountAb_card_cells__e832cbba1f95
-- name    : P2M_Formalism_L2_SG_Pf_CountAb_card_cells__e832cbba1f95
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:18:36.541479+00:00
-- url     : https://prove2.me/theorems/88085887-af8e-558c-9c60-d5d998dd1836
-- title:
--   P2 M Formalism L2 SG Pf Count Ab card cells  e832cbba1f95: P2 M Formalism L2 SG Pf Count Ab card cells  e832cbba1f95
-- statement:
--   The P2 M Formalism L2 SG Pf Count Ab card cells  e832cbba1f95 construction uses the P2 M Formalism L2 SG Pf Count Ab card cells  e832cbba1f95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IndexEqRelIndex.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IndexEqRelIndex.lean#L39-L40

import Mathlib
import Definitions.hex_2b.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CardCells
import Definitions.hex_fd.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IndexEqRelIndex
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

theorem P2M_Formalism_L2_SG_Pf_CountAb_card_cells__e832cbba1f95 (hD : Data W S N' K π) :
    Nat.card (Quotient (cellRel W N' K g)) = ((Hs W K g).map π).relIndex (K ⊓ S) := by sorry

alias «Formalism».«L2».«SG».«Pf».«CountAb».«card_cells'» := P2M_Formalism_L2_SG_Pf_CountAb_card_cells__e832cbba1f95
