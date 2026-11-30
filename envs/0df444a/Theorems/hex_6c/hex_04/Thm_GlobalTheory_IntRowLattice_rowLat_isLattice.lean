-- Prove2me | Theorems.hex_6c.hex_04.Thm_GlobalTheory_IntRowLattice_rowLat_isLattice
-- name    : GlobalTheory.IntRowLattice.rowLat_isLattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:40:04.823808+00:00
-- url     : https://prove2.me/theorems/6c04790c-4bc5-47d7-a4c2-ba0fd2e91a05
-- title:
--   Int Row Lattice: row Lat is Lattice
-- statement:
--   The Int Row Lattice construction uses the row Lat is Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlNormalForm.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlNormalForm.lean#L19-L31

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_3b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.IntRowLattice
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IntRowLattice.rowLat_isLattice {n d : ℕ} (X : Matrix (Fin n) (Fin d) k) (c : k) (hc : c ≠ 0) :
    (rowLat X c).IsLattice k := by sorry
