-- Prove2me | Theorems.hex_a3.hex_27.Thm_GlobalTheory_T_semistable_lattice_rank
-- name    : GlobalTheory.T.semistable_lattice_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:37:23.866922+00:00
-- url     : https://prove2.me/theorems/a3277554-eb4c-512e-b175-747fba245547
-- title:
--   T: semistable lattice rank
-- statement:
--   The T construction uses the semistable lattice rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemistableLatticeRankStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemistableLatticeRankStatement.lean#L7-L8

import Mathlib
import Definitions.hex_60.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemistableLatticeRank
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemistableLatticeRankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.LieRead
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semistable_lattice_rank : ∀ (D : D7) (O : Setup D) (K : Type) [Field K] [NumberField K] (F : SemiFib K), F.P₀.g = (letters O.S.Dw).length → Full F.lieLat → ∀ (τ : D.host.E →+* ℂ) (k : ℕ), k ≤ O.S.Dw.mult τ → latRank K (stepLat O F τ k) = k := by sorry
