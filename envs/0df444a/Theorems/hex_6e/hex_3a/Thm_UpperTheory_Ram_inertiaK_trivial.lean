-- Prove2me | Theorems.hex_6e.hex_3a.Thm_UpperTheory_Ram_inertiaK_trivial
-- name    : UpperTheory.Ram.inertiaK_trivial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:25:02.866272+00:00
-- url     : https://prove2.me/theorems/6e3a68fc-ee25-54d4-8555-6702c3aa27cc
-- title:
--   Ram: inertia K trivial
-- statement:
--   The Ram construction uses the inertia K trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/OffSmall.lean#L68-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/OffSmall.lean#L68-L86

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Ideal Formalism.BasicNotions
open scoped Pointwise
open UpperTheory UpperTheory.Ram
variable {R : Ranks} (H : Host R)

theorem UpperTheory.Ram.inertiaK_trivial {l : ℕ} (hl : l.Prime) (hs : l ∉ H.small) (hq : l ≠ H.q) (P : Ideal (𝓞 H.E)) [hP : P.IsPrime]
    (hlP : (l : 𝓞 H.E) ∈ P) (σ : H.E ≃ₐ[H.K] H.E) (hσ : ∀ x : 𝓞 H.E, σ • x - x ∈ P) : σ = 1 := by sorry
