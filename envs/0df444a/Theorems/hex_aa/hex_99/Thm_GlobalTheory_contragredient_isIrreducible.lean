-- Prove2me | Theorems.hex_aa.hex_99.Thm_GlobalTheory_contragredient_isIrreducible
-- name    : GlobalTheory.contragredient_isIrreducible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:03.045055+00:00
-- url     : https://prove2.me/theorems/aa996def-6cee-5c05-ab2b-799a5a7d7d45
-- title:
--   Global Theory: contragredient is Irreducible
-- statement:
--   The Global Theory construction uses the contragredient is Irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContragredientIsIrreducibleFiniteDimensional.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContragredientIsIrreducibleFiniteDimensional.lean#L7-L38

import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_1a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContragredientIsIrreducibleFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.contragredient_isIrreducible : ∀ (k : Type) [Field k] (G : Type) [Group G] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V), ρ.IsIrreducible → ρ.dual.IsIrreducible := by sorry
