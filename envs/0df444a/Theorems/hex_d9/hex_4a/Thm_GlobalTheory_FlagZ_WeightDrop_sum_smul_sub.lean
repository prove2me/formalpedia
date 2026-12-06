-- Prove2me | Theorems.hex_d9.hex_4a.Thm_GlobalTheory_FlagZ_WeightDrop_sum_smul_sub
-- name    : GlobalTheory.FlagZ.WeightDrop.sum_smul_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:45:07.68922+00:00
-- url     : https://prove2.me/theorems/d94a619d-ba6f-5d1e-a1cf-a95faa5e8c55
-- title:
--   Weight Drop: sum smul sub
-- statement:
--   The Weight Drop construction uses the sum smul sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometricPullDetDual.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometricPullDetDual.lean#L16-L25

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricPullDetDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.HermLB
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.WeightDrop

theorem GlobalTheory.FlagZ.WeightDrop.sum_smul_sub {G : Type*} [AddCommGroup G] {N : ℕ} (F : Fin (N + 1) → G) (m : Fin N → ℤ) :
    ∑ i : Fin N, m i • (F i.castSucc - F i.succ) =
      ∑ l : Fin (N + 1), ((if h : (l : ℕ) < N then m ⟨l, h⟩ else 0) -
        (if h : 0 < (l : ℕ) then m ⟨l - 1, by have := l.isLt; omega⟩ else 0)) • F l := by sorry
