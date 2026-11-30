-- Prove2me | Theorems.hex_66.hex_98.Thm_Formalism_GM_FockB_disj_VL
-- name    : Formalism.GM.FockB.disj_VL
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:42:19.344295+00:00
-- url     : https://prove2.me/theorems/66980057-cbfa-4df3-ac07-e4c438f56283
-- title:
--   Fock B: disj VL
-- statement:
--   The Fock B construction uses the disj VL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/FockBlocks.lean#L253-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/FockBlocks.lean#L253-L255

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
open MvPolynomial Finset
variable {k σ α : Type} [Field k] {r : ℕ} (w e : α → Fin r → σ) (zv sv : α → σ) (z : α → ℕ)
variable {w e zv sv z}

theorem Formalism.GM.FockB.disj_VL {a : α} {L : List α} (h : ∀ b ∈ L, Disjoint (Va w e zv sv a) (Va w e zv sv b)) :
    Disjoint (Va w e zv sv a) (VL w e zv sv L) := by sorry
