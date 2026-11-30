-- Prove2me | Theorems.hex_a7.hex_81.Thm_CrystallineSemistableComparison_RelDim_isOpen_chart
-- name    : CrystallineSemistableComparison.RelDim.isOpen_chart
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:53:01.920046+00:00
-- url     : https://prove2.me/theorems/a781daee-7e41-5944-a31c-72f5d81ae0d8
-- title:
--   Rel Dim: is Open chart
-- statement:
--   The Rel Dim construction uses the is Open chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/RelDim.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/RelDim.lean#L65-L68

import Mathlib
import Definitions.hex_3f.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_RelDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open CrystallineSemistableComparison
open CrystallineSemistableComparison.RelDim
variable {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))

theorem CrystallineSemistableComparison.RelDim.isOpen_chart (n : ℕ) : IsOpen {x | Chart f n x} := by sorry
