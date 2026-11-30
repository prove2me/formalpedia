-- Prove2me | Theorems.hex_70.hex_c9.Thm_GlobalTheory_GaloisTwist_map_mem_div
-- name    : GlobalTheory.GaloisTwist.map_mem_div
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:41:07.642246+00:00
-- url     : https://prove2.me/theorems/70c9d23c-e4b6-56f2-aa73-09cf8c73847d
-- title:
--   Galois Twist: map mem div
-- statement:
--   The Galois Twist construction uses the map mem div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSelfDualPairGaloisConjugateHomLattice.lean#L42-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSelfDualPairGaloisConjugateHomLattice.lean#L42-L61

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7c.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_KcDiffSmulMem
import Definitions.hex_1a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSelfDualPairGaloisConjugateHomLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.GaloisTwist
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.GaloisTwist.map_mem_div (σ : E ≃ₐ[ℚ] E) {I J : Ideal (𝓞 E)} (hJ : J ≠ ⊥) {x : E}
    (hx : x ∈ (I : FractionalIdeal (𝓞 E)⁰ E) / (J : FractionalIdeal (𝓞 E)⁰ E)) :
    σ x ∈ ((σ • I : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) /
      ((σ • J : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) := by sorry
