-- Prove2me | Theorems.hex_d2.hex_72.Thm_UpperTheory_KStar_Cyc_fix_mul
-- name    : UpperTheory.KStar.Cyc.fix_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:22.77405+00:00
-- url     : https://prove2.me/theorems/d272a55a-6e9e-59b1-a7db-f83871b81776
-- title:
--   Cyc: fix mul
-- statement:
--   The Cyc construction uses the fix mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/FiniteDimensionalRoots.lean#L102-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/FiniteDimensionalRoots.lean#L102-L115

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

theorem UpperTheory.KStar.Cyc.fix_mul {Ω : Type} [Field Ω] (σ : Ω →+* Ω) {a b : ℕ} (hab : Nat.Coprime a b)
    (ha : ∀ t : Ω, t ^ a = 1 → σ t = t) (hb : ∀ t : Ω, t ^ b = 1 → σ t = t) (h0 : a * b ≠ 0) (t : Ω)
    (ht : t ^ (a * b) = 1) : σ t = t := by sorry
