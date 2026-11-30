-- Prove2me | Theorems.hex_cf.hex_7e.Thm_CrystallineSemistableComparison_Onto_sum_coord_basis_dual
-- name    : CrystallineSemistableComparison.Onto.sum_coord_basis_dual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:16:58.46356+00:00
-- url     : https://prove2.me/theorems/cf7e10cd-6846-481e-a199-354e215bedaa
-- title:
--   Onto: sum coord basis dual
-- statement:
--   The Onto construction uses the sum coord basis dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/SumCoordBasisDual.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/SumCoordBasisDual.lean#L27-L31

import Mathlib
import Definitions.hex_8e.hex_3b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_SumCoordBasisDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto

theorem CrystallineSemistableComparison.Onto.sum_coord_basis_dual {K C V : Type*} [Field K] [CommRing C] [AddCommGroup V] [Module K V] (κ : K →+* C) (h : Module.Dual K V →+ C) (l : ∀ (k : K) φ, h (k • φ) = κ k * h φ) {m : ℕ} (b : Module.Basis (Fin m) K V) (F : Module.Dual K V) : ∑ s, h (b.coord s) * κ (F (b s)) = h F := by sorry
