-- Prove2me | Theorems.hex_4c.hex_99.Thm_GlobalTheory_CuspInv_mem_aroots_iff
-- name    : GlobalTheory.CuspInv.mem_aroots_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:02:50.107796+00:00
-- url     : https://prove2.me/theorems/4c991294-8935-51dc-9744-31db07bb2fd5
-- title:
--   Cusp Inv: mem aroots iff
-- statement:
--   The Cusp Inv construction uses the mem aroots iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharacterCoxeterTorusInvEqAtInverse.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCuspidalCharacterCoxeterTorusInvEqAtInverse.lean#L64-L70

import Mathlib
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LevelCuspCharacters
import Definitions.hex_9a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCuspidalCharacterCoxeterTorusInvEqAtInverse
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CuspInv
open GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.CuspInv.mem_aroots_iff {k L ι : Type} [Field k] [Field L] [Algebra k L] [Fintype ι] [DecidableEq ι]
    (h : Matrix ι ι k) (z : L) :
    z ∈ h.charpoly.aroots L ↔
      Module.End.eigenspace (Matrix.toLin' (h.map (algebraMap k L))) z ≠ ⊥ := by sorry
