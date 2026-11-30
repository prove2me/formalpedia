-- Prove2me | Theorems.hex_60.hex_4f.Thm_GlobalTheory_T_exists_scaled_periodPair_invariants
-- name    : GlobalTheory.T.exists_scaled_periodPair_invariants
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:39:01.246829+00:00
-- url     : https://prove2.me/theorems/604f3178-1354-5631-aef6-9c544a42390e
-- title:
--   T: exists scaled period Pair invariants
-- statement:
--   The T construction uses the exists scaled period Pair invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScaledPeriodPairInvariantsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsScaledPeriodPairInvariantsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_7d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaledPeriodPairInvariants
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_5a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaledPeriodPairInvariantsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_scaled_periodPair_invariants : ∀ (L : PeriodPair) (c : ℂ), c ≠ 0 → ∃ L' : PeriodPair, (∀ z, c * z ∈ L'.lattice ↔ z ∈ L.lattice) ∧ L'.g₂ = (c ^ 4)⁻¹ * L.g₂ ∧ L'.g₃ = (c ^ 6)⁻¹ * L.g₃ ∧ (∀ z, L'.derivWeierstrassP (c * z) = (c ^ 3)⁻¹ * L.derivWeierstrassP z) ∧ (latticeCurve L').j = (latticeCurve L).j := by sorry
