-- Prove2me | Theorems.hex_6b.hex_51.Thm_GlobalTheory_CyclotomicH2Bound_out_smul
-- name    : GlobalTheory.CyclotomicH2Bound.out_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:12.48917+00:00
-- url     : https://prove2.me/theorems/6b514e68-f7be-4569-90bd-4d75bccf073a
-- title:
--   Cyclotomic H2 Bound: out smul
-- statement:
--   The Cyclotomic H2 Bound construction uses the out smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H2BoundedTwist.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H2BoundedTwist.lean#L80-L85

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_5f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2BoundedTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.CyclotomicH2Bound
open GlobalTheory.ShapeNeg
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.CyclotomicH2Bound.out_smul {N : Type} [AddCommGroup N] [Module O N] {ϖ : O} (k : ℕ) {z : N}
    (hz : (ϖ ^ k) • z = 0) (t : O) : (Ideal.Quotient.mk (Ideal.span {ϖ ^ k}) t).out • z = t • z := by sorry
