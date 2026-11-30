-- Prove2me | Theorems.hex_ab.hex_2f.Thm_UpperTheory_finite_of_finite_extensions
-- name    : UpperTheory.finite_of_finite_extensions
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:26:01.120402+00:00
-- url     : https://prove2.me/theorems/ab2f02a3-ea49-4290-a896-919d91e4864c
-- title:
--   Upper Theory: finite of finite extensions
-- statement:
--   The Upper Theory construction uses the finite of finite extensions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteOfFiniteExtensions.lean#L60-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteOfFiniteExtensions.lean#L60-L74

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_17.hex_f3.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsComplexExtensionCountable
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_f8.hex_ec.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteOfFiniteExtensions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing NumberField IsDedekindDomain GlobalTheory.ValCount
open scoped Classical

theorem UpperTheory.finite_of_finite_extensions :
    ∀ (K L : Type) [Field K] [Field L] [Countable L] (φ : K →+* L) (ι : K →+* ℂ), {q : L →+* ℂ | q.comp φ = ι}.Finite → φ.Finite := by sorry
