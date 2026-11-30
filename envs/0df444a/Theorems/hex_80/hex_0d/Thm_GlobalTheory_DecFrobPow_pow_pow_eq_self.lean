-- Prove2me | Theorems.hex_80.hex_0d.Thm_GlobalTheory_DecFrobPow_pow_pow_eq_self
-- name    : GlobalTheory.DecFrobPow.pow_pow_eq_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:55:01.989757+00:00
-- url     : https://prove2.me/theorems/800d6cc5-1acb-570e-ae2c-3ea0c650936d
-- title:
--   Dec Frob Pow: pow pow eq self
-- statement:
--   The Dec Frob Pow construction uses the pow pow eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionGroupActsResiduesFrobeniusPower.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionGroupActsResiduesFrobeniusPower.lean#L91-L95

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

theorem GlobalTheory.DecFrobPow.pow_pow_eq_self {R : Type} [Monoid R] {r : R} {M : ℕ} (h : r ^ M = r) (b : ℕ) :
    r ^ (M ^ b) = r := by sorry
