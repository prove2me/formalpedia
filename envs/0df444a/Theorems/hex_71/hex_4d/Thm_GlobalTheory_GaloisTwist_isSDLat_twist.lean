-- Prove2me | Theorems.hex_71.hex_4d.Thm_GlobalTheory_GaloisTwist_isSDLat_twist
-- name    : GlobalTheory.GaloisTwist.isSDLat_twist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:41:02.437123+00:00
-- url     : https://prove2.me/theorems/714d626d-10c3-5572-9ff8-23e5feb9d82e
-- title:
--   Galois Twist: is SDLat twist
-- statement:
--   The Galois Twist construction uses the is SDLat twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSelfDualPairGaloisConjugateHomLattice.lean#L96-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSelfDualPairGaloisConjugateHomLattice.lean#L96-L171

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7c.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_KcDiffSmulMem
import Definitions.hex_1a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSelfDualPairGaloisConjugateHomLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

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
variable [StarRing E]

theorem GlobalTheory.GaloisTwist.isSDLat_twist (σ : E ≃ₐ[ℚ] E) (hs : ∀ x, σ (star x) = star (σ x)) {C : Set E}
    (h1 : ∀ c ∈ C, ∀ d ∈ C, star c * d ∈ (algebraMap (𝓞 E) E).range)
    {ι : Type} [Fintype ι] {c d : ι → E} (hc : ∀ i, c i ∈ C) (hd : ∀ i, d i ∈ C)
    (h2 : ∑ i, star (c i) * d i = 1) {N : ℕ} {L : Submodule (𝓞 E) (Fin N → E)}
    (hL : IsSDLat E N L) : IsSDLat E N (twist σ C L) := by sorry
