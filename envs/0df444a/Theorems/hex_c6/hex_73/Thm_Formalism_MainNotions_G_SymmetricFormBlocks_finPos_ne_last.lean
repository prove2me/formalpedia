-- Prove2me | Theorems.hex_c6.hex_73.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_finPos_ne_last
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.finPos_ne_last
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:10.489108+00:00
-- url     : https://prove2.me/theorems/c6732e63-e025-43ce-9656-19d2f4bd5e4b
-- title:
--   Symmetric Form Blocks: fin Pos ne last
-- statement:
--   The Symmetric Form Blocks construction uses the fin Pos ne last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/FinPosEqCast.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/FinPosEqCast.lean#L43-L48

import Definitions.hex_df.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ProdProdIte
import Definitions.hex_46.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinPosEqCast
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
open Finset Formalism.GM Formalism.GM.M
open scoped Nat
variable (p : ℕ) [hp : Fact p.Prime] {N r : ℕ} [NeZero r] (G : M.BlockData N)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.finPos_ne_last (k : ℕ) (hk : k < N) : M.finPos N k ≠ Fin.last N := by sorry
