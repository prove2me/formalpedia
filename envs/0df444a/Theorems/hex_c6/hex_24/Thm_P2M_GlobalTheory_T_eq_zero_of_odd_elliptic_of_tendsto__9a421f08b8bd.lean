-- Prove2me | Theorems.hex_c6.hex_24.Thm_P2M_GlobalTheory_T_eq_zero_of_odd_elliptic_of_tendsto__9a421f08b8bd
-- name    : P2M_GlobalTheory_T_eq_zero_of_odd_elliptic_of_tendsto__9a421f08b8bd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:24.771181+00:00
-- url     : https://prove2.me/theorems/c6242ec7-447b-5e67-805a-30e6439b80af
-- title:
--   P2 M Global Theory T eq zero of odd elliptic of tendsto  9a421f08b8bd: P2 M Global Theory T eq zero of odd elliptic of tendsto  9a421f08b8bd
-- statement:
--   The P2 M Global Theory T eq zero of odd elliptic of tendsto  9a421f08b8bd construction uses the P2 M Global Theory T eq zero of odd elliptic of tendsto  9a421f08b8bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfOddEllipticOfTendstoStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfOddEllipticOfTendstoStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ce.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfOddEllipticOfTendsto
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_09.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfOddEllipticOfTendstoStatement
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

theorem P2M_GlobalTheory_T_eq_zero_of_odd_elliptic_of_tendsto__9a421f08b8bd : ∀ (L : PeriodPair) (f : ℂ → ℂ), (∀ z, z ∉ L.lattice → DifferentiableAt ℂ f z) → (∀ z l, z ∉ L.lattice → l ∈ L.lattice → f (z + l) = f z) → (∀ z, z ∉ L.lattice → f (-z) = -f z) → Filter.Tendsto (fun z : ℂ => z ^ 3 * f z) (𝓝[≠] 0) (𝓝 0) → ∀ z, z ∉ L.lattice → f z = 0 := by sorry

alias «GlobalTheory».«T».«eq_zero_of_odd_elliptic_of_tendsto'» := P2M_GlobalTheory_T_eq_zero_of_odd_elliptic_of_tendsto__9a421f08b8bd
