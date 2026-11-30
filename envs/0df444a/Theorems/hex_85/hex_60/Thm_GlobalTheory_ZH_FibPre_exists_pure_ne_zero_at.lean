-- Prove2me | Theorems.hex_85.hex_60.Thm_GlobalTheory_ZH_FibPre_exists_pure_ne_zero_at
-- name    : GlobalTheory.ZH.FibPre.exists_pure_ne_zero_at
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:57:40.671013+00:00
-- url     : https://prove2.me/theorems/85603637-38a5-4d45-b847-ba0a97001b5a
-- title:
--   Fib Pre: exists pure ne zero at
-- statement:
--   The Fib Pre construction uses the exists pure ne zero at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPureWeightSectionNeZeroAt.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPureWeightSectionNeZeroAt.lean#L13-L19

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_ce.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPowerStatement
import Definitions.hex_e7.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOfUnitAt
import Definitions.hex_cc.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionNeZeroAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ZH

theorem GlobalTheory.ZH.FibPre.exists_pure_ne_zero_at :
    Out.Laws → Out.Laws2 → (∀ (k : Type) [Field k] [IsAlgClosed k] (Φ : FibPre k) (N : ℕ), 4 ≤ N → Φ.Pol N → ∀ (α : Φ.E.X) (x : Φ.Pt), ∃ φ : (Φ.H 1).Sec, Φ.Pure α φ ∧ ⊤ ≤ x.left ⁻¹ᵁ Out.nonzeroLocus φ) := by sorry
