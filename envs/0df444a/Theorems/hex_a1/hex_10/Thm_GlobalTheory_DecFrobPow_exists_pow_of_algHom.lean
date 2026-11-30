-- Prove2me | Theorems.hex_a1.hex_10.Thm_GlobalTheory_DecFrobPow_exists_pow_of_algHom
-- name    : GlobalTheory.DecFrobPow.exists_pow_of_algHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:54:49.344854+00:00
-- url     : https://prove2.me/theorems/a110ba0e-8b15-50b9-b9e9-6b68a1d31e85
-- title:
--   Dec Frob Pow: exists pow of alg Hom
-- statement:
--   The Dec Frob Pow construction uses the exists pow of alg Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionGroupActsResiduesFrobeniusPower.lean#L14-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionGroupActsResiduesFrobeniusPower.lean#L14-L41

import Mathlib
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
import Definitions.hex_ed.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowCharPowEqSelf
import Definitions.hex_cf.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupActsResiduesFrobeniusPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
noncomputable section
open GlobalTheory GlobalTheory.DecFrobPow

theorem GlobalTheory.DecFrobPow.exists_pow_of_algHom {k F : Type} [Field k] [Field F] [Fintype F] [Algebra F k]
    (τ : k →ₐ[F] k) {a : ℕ} (ha : 0 < a) :
    ∃ j : ℕ, ∀ x : k, x ^ (Fintype.card F ^ a) = x → τ x = x ^ (Fintype.card F ^ j) := by sorry
