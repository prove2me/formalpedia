-- Prove2me | Theorems.hex_63.hex_7e.Thm_GlobalTheory_CyclotomicH2Bound_td_sub
-- name    : GlobalTheory.CyclotomicH2Bound.td_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:13.576719+00:00
-- url     : https://prove2.me/theorems/637e2c82-5197-5053-8b0a-20b9c26ed5bb
-- title:
--   Cyclotomic H2 Bound: td sub
-- statement:
--   The Cyclotomic H2 Bound construction uses the td sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H2BoundedTwist.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H2BoundedTwist.lean#L75-L76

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

theorem GlobalTheory.CyclotomicH2Bound.td_sub {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (φ : TDual R M)
    (x y : M) : φ (x - y) = φ x - φ y := by sorry
