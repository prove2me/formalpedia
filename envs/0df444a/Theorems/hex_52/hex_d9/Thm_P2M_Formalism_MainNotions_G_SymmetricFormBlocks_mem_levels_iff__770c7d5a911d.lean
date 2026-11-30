-- Prove2me | Theorems.hex_52.hex_d9.Thm_P2M_Formalism_MainNotions_G_SymmetricFormBlocks_mem_levels_iff__770c7d5a911d
-- name    : P2M_Formalism_MainNotions_G_SymmetricFormBlocks_mem_levels_iff__770c7d5a911d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:03:54.640367+00:00
-- url     : https://prove2.me/theorems/52d9829c-a763-5c84-a4b0-fde4581f661e
-- title:
--   P2 M Formalism Main Notions G Symmetric Form Blocks mem levels iff  770c7d5a911d: P2 M Formalism Main Notions G Symmetric Form Blocks mem levels iff  770c7d5a911d
-- statement:
--   The P2 M Formalism Main Notions G Symmetric Form Blocks mem levels iff  770c7d5a911d construction uses the P2 M Formalism Main Notions G Symmetric Form Blocks mem levels iff  770c7d5a911d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/MemLevelsIff.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/MemLevelsIff.lean#L9-L23

import Definitions.hex_40.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankSpanImageLe
import Definitions.hex_f5.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MemLevelsIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction

theorem P2M_Formalism_MainNotions_G_SymmetricFormBlocks_mem_levels_iff__770c7d5a911d {N : ℕ} (G : Formalism.GM.M.BlockData N) (x : (Fin G.T.t → ℕ) × ℕ) :
    x ∈ levels G ↔ G.LevelOK x.1 x.2 := by sorry

alias «Formalism».«MainNotions».«G».«SymmetricFormBlocks».«mem_levels_iff'» := P2M_Formalism_MainNotions_G_SymmetricFormBlocks_mem_levels_iff__770c7d5a911d
