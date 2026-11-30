-- Prove2me | Theorems.hex_b1.hex_c5.Thm_Formalism_GM_FockB_fock_blocks_of_weights
-- name    : Formalism.GM.FockB.fock_blocks_of_weights
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:14:00.212806+00:00
-- url     : https://prove2.me/theorems/b1c5a755-7c82-4e67-bed8-2c6d717b4be7
-- title:
--   Fock B: fock blocks of weights
-- statement:
--   The Fock B construction uses the fock blocks of weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/FockBlocks.lean#L689-L734
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/FockBlocks.lean#L689-L734

import Definitions.hex_a0.hex_02.Def_Formalism_MahlerMeasure_LevelLattice
import Definitions.hex_1b.hex_6d.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_RemoveS
import Definitions.hex_2d.hex_b9.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_LevelDecomp
import Definitions.hex_3c.hex_93.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_FockBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.FockB
open MvPolynomial Finset Formalism.GM.M

theorem Formalism.GM.FockB.fock_blocks_of_weights : M.FockBlocks := by sorry
