-- Prove2me | Theorems.hex_a5.hex_2a.Thm_GlobalTheory_ShapeNeg_natDegree_minpoly_le_card_pow_eq_one
-- name    : GlobalTheory.ShapeNeg.natDegree_minpoly_le_card_pow_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:58.420657+00:00
-- url     : https://prove2.me/theorems/a52a13d6-dfc4-4c07-be6d-ea2ddc3fd5f4
-- title:
--   Shape Neg: nat Degree minpoly le card pow eq one
-- statement:
--   The Shape Neg construction uses the nat Degree minpoly le card pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisPowMovesPadicRootOfUnity.lean#L32-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisPowMovesPadicRootOfUnity.lean#L32-L67

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_9b.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PowLtFirstRadius
import Definitions.hex_eb.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardPowEqOneLeOfIsCyclicUnits
import Definitions.hex_aa.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPowMovesPadicRootOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
open Polynomial IntermediateField
open GlobalTheory GlobalTheory.ShapeNeg

theorem GlobalTheory.ShapeNeg.natDegree_minpoly_le_card_pow_eq_one {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {N : ℕ} [NeZero N] {ζ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ N) (k : ℕ) (hfix : ∀ σ : Formalism.GaloisCohomology.GK p K, (σ ^ k) ζ = ζ) :
    (minpoly K ζ).natDegree ≤ Nat.card {x : ZMod N // x ^ k = 1} := by sorry
