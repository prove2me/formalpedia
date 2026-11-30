-- Prove2me | Theorems.hex_b0.hex_19.Thm_GlobalTheory_T_isArtinianRing_kummerAdjoinRoot_quotient_root
-- name    : GlobalTheory.T.isArtinianRing_kummerAdjoinRoot_quotient_root
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:27:42.077278+00:00
-- url     : https://prove2.me/theorems/b019a4d7-dc0a-4014-acf3-827386a1394a
-- title:
--   T: is Artinian Ring kummer Adjoin Root quotient root
-- statement:
--   The T construction uses the is Artinian Ring kummer Adjoin Root quotient root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArtinianRingKummerAdjoinRootQuotientRootStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArtinianRingKummerAdjoinRootQuotientRootStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingKummerAdjoinRootQuotientRoot
import Mathlib
import Definitions.hex_c0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingKummerAdjoinRootQuotientRootStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isArtinianRing_kummerAdjoinRoot_quotient_root : ∀ (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (ϖ : A) (u : Aˣ) (m k : ℕ), Irreducible ϖ → IsUnit (m : A) → 0 < k → IsArtinianRing (AdjoinRoot (Polynomial.X ^ k - Polynomial.C (AdjoinRoot.of (Polynomial.X ^ m - Polynomial.C (u : A) : Polynomial A) ϖ * AdjoinRoot.root (Polynomial.X ^ m - Polynomial.C (u : A) : Polynomial A)) : Polynomial (AdjoinRoot (Polynomial.X ^ m - Polynomial.C (u : A) : Polynomial A))) ⧸ Ideal.span {AdjoinRoot.root (Polynomial.X ^ k - Polynomial.C (AdjoinRoot.of (Polynomial.X ^ m - Polynomial.C (u : A) : Polynomial A) ϖ * AdjoinRoot.root (Polynomial.X ^ m - Polynomial.C (u : A) : Polynomial A)) : Polynomial (AdjoinRoot (Polynomial.X ^ m - Polynomial.C (u : A) : Polynomial A)))}) := by sorry
