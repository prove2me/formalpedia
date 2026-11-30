-- Prove2me | Theorems.hex_cb.hex_4b.Thm_UpperTheory_KStar_Cyc_kw_le_roots
-- name    : UpperTheory.KStar.Cyc.kw_le_roots
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:39:47.288402+00:00
-- url     : https://prove2.me/theorems/cb4b2db7-2a38-418c-a174-0f476d9853ac
-- title:
--   Cyc: kw le roots
-- statement:
--   The Cyc construction uses the kw le roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/FiniteDimensionalRoots.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/FiniteDimensionalRoots.lean#L53-L57

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_ec.hex_f4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FiniteDimensionalRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open UpperTheory UpperTheory.KStar UpperTheory.KStar.Cyc
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.KStar.Cyc.kw_le_roots {φ : Formalism.HC.Frame} (H : Formalism.HC.HostRaw φ) {Ω : Type} [Field Ω] [Algebra H.E Ω]
    {Gw : Subgroup (Ω ≃ₐ[H.E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
    (B : LocBridge l H.E Ω Gw O) :
    B.Kw.1 ≤ IntermediateField.adjoin ℚ_[l] {x : Om l | x ^ Nat.lcm l H.condN = 1} := by sorry
