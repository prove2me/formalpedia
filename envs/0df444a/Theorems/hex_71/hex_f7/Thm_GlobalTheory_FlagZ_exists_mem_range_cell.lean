-- Prove2me | Theorems.hex_71.hex_f7.Thm_GlobalTheory_FlagZ_exists_mem_range_cell
-- name    : GlobalTheory.FlagZ.exists_mem_range_cell
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:53:41.488197+00:00
-- url     : https://prove2.me/theorems/71f7c11a-719e-520a-8ffb-7fccfe182f5c
-- title:
--   Flag Z: exists mem range cell
-- statement:
--   The Flag Z construction uses the exists mem range cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPointInSomeCell.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPointInSomeCell.lean#L36-L49

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_fe.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOrbitMapSurjectiveStatement
import Definitions.hex_cb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPermRowsLeadingMinorsNeZeroOfDetNeZero
import Definitions.hex_89.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLuDecompositionExistsStatement
import Definitions.hex_3d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagZ

theorem GlobalTheory.FlagZ.exists_mem_range_cell (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1))
    (x : Part a l) : ∃ w : ι → Equiv.Perm (Fin N), x ∈ Set.range (cell a l w) := by sorry
