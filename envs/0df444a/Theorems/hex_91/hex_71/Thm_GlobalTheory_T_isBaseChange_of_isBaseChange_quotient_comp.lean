-- Prove2me | Theorems.hex_91.hex_71.Thm_GlobalTheory_T_isBaseChange_of_isBaseChange_quotient_comp
-- name    : GlobalTheory.T.isBaseChange_of_isBaseChange_quotient_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:26:28.693271+00:00
-- url     : https://prove2.me/theorems/91716f6e-272f-52c8-9477-646fbaa9c0da
-- title:
--   T: is Base Change of is Base Change quotient comp
-- statement:
--   The T construction uses the is Base Change of is Base Change quotient comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBaseChangeOfIsBaseChangeQuotientStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBaseChangeOfIsBaseChangeQuotientStatement.lean#L10-L11

import Mathlib
import Definitions.hex_65.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseChangeOfIsBaseChangeQuotient
import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_78.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfBijectiveBaseChangeQuotientJacobsonStatement
import Definitions.hex_7f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBaseChangeOfIsBaseChangeQuotientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isBaseChange_of_isBaseChange_quotient_comp : ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (𝔞 : Ideal S), 𝔞 ≤ Ideal.jacobson ⊥ → ∀ (P : Type) [AddCommGroup P] [Module R P] [Module.Finite R P] (V : Type) [AddCommGroup V] [Module S V] [Module R V] [IsScalarTower R S V] [Module.Finite S V] [Module.Projective S V] (W : Type) [AddCommGroup W] [Module (S ⧸ 𝔞) W] [Module S W] [Module R W] [IsScalarTower S (S ⧸ 𝔞) W] [IsScalarTower R (S ⧸ 𝔞) W] [IsScalarTower R S W] (u : P →ₗ[R] V) (g : V →ₗ[S] W), IsBaseChange (S ⧸ 𝔞) g → IsBaseChange (S ⧸ 𝔞) (g.restrictScalars R ∘ₗ u) → IsBaseChange S u := by sorry
