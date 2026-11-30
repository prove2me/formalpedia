-- Prove2me | Theorems.hex_54.hex_98.Thm_GlobalTheory_TopVanish_addHom_eq_zero
-- name    : GlobalTheory.TopVanish.addHom_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:02:52.878992+00:00
-- url     : https://prove2.me/theorems/5498eb41-5c22-5df8-aae3-04be2d0422ed
-- title:
--   Top Vanish: add Hom eq zero
-- statement:
--   The Top Vanish construction uses the add Hom eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VanishOfLattice.lean#L52-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VanishOfLattice.lean#L52-L70

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_89.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZeroStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_22.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep GoodO)
open GlobalTheory GlobalTheory.TopVanish

theorem GlobalTheory.TopVanish.addHom_eq_zero {k G V A : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup A]
    (ρ : Representation k G V) (c : G → ℕ)
    (h : ∀ p : V →ₗ[k] k, (∀ g x, p (ρ g x) = (c g : k) * p x) → p = 0)
    (φ : V →+ A) (hφ : ∀ g x, φ (ρ g x) = c g • φ x) : φ = 0 := by sorry
