-- Prove2me | Theorems.hex_b9.hex_35.Thm_GlobalTheory_T_tameInvariantKilledSmoothSpace_centre_mem
-- name    : GlobalTheory.T.tameInvariantKilledSmoothSpace_centre_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:20:56.952297+00:00
-- url     : https://prove2.me/theorems/b935a986-db44-5e11-8a40-5e0de5680841
-- title:
--   T: tame Invariant Killed Smooth Space centre mem
-- statement:
--   The T construction uses the tame Invariant Killed Smooth Space centre mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameInvariantKilledSmoothSpaceCentreMemStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TameInvariantKilledSmoothSpaceCentreMemStatement.lean#L9-L10

import Mathlib
import Definitions.hex_3d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameInvariantKilledSmoothSpaceCentreMem
import Mathlib
import Definitions.hex_bd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKilled
import Definitions.hex_50.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainMeasureFinite
import Definitions.hex_0d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCentreAnnihilatorCompatibleMaps
import Definitions.hex_63.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameInvariantKilledSmoothSpaceCentreMemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.AutGrowth
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tameInvariantKilledSmoothSpace_centre_mem : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (b : ℕ) (L : Subgroup (GL (Fin b) (Af E))) (W : Submodule ℂ (Kinf E b → ℂ)), FiniteDimensional ℂ W → ∀ (q : (E →+* ℂ) → ℂ → Polynomial ℂ) (z : Module.End ℂ (Sm E b)), z ∈ Zalg E b → ∀ ψ ∈ GlobalTheory.CapKilled.space E b L W q, z ψ ∈ GlobalTheory.CapKilled.space E b L W q := by sorry
