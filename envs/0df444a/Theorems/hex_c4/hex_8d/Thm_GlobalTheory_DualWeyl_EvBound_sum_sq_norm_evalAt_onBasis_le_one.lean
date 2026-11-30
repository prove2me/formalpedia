-- Prove2me | Theorems.hex_c4.hex_8d.Thm_GlobalTheory_DualWeyl_EvBound_sum_sq_norm_evalAt_onBasis_le_one
-- name    : GlobalTheory.DualWeyl.EvBound.sum_sq_norm_evalAt_onBasis_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:29:13.841769+00:00
-- url     : https://prove2.me/theorems/c48dbd1f-3fc5-575e-a98f-52854e0983a3
-- title:
--   Ev Bound: sum sq norm eval At on Basis le one
-- statement:
--   The Ev Bound construction uses the sum sq norm eval At on Basis le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylOrthonormalBasisValuesAtUnitarySumSqLeOn.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylOrthonormalBasisValuesAtUnitarySumSqLeOn.lean#L24-L26

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_65.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylExtremalReproducingNormSqOne
import Definitions.hex_7c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylOrthonormalBasisValuesAtUnitarySumSqLeOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
open GlobalTheory GlobalTheory.DualWeyl GlobalTheory.DualWeyl.EvBound

theorem GlobalTheory.DualWeyl.EvBound.sum_sq_norm_evalAt_onBasis_le_one : ∀ (n : ℕ) (la : Fin n → ℕ), Antitone la → ∀ u : UN n,
    ∑ i, ‖evalAt u.1 (((toSpace la).symm (onBasis la i) : nabla la ℂ) : Pol n ℂ)‖ ^ 2 ≤ 1 := by sorry
