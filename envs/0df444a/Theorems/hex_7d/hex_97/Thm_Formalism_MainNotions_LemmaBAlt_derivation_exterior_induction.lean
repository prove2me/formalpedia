-- Prove2me | Theorems.hex_7d.hex_97.Thm_Formalism_MainNotions_LemmaBAlt_derivation_exterior_induction
-- name    : Formalism.MainNotions.LemmaBAlt.derivation_exterior_induction
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:15:19.433083+00:00
-- url     : https://prove2.me/theorems/7d976892-cc18-5a96-8f29-45ed37696465
-- title:
--   Lemma BAlt: derivation exterior induction
-- statement:
--   The Lemma BAlt construction uses the derivation exterior induction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L609-L624
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L609-L624

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.derivation_exterior_induction {n : ℕ} {P : Type*} [CommRing P] (D : P →+ P) (hD : ∀ u v, D (u * v) = u * D v + v * D u)
    (o : Fin n → Module.End P (Finset (Fin n) → P))
    (ho : ∀ m K J, D (o m K J) = o m (fun J => D (K J)) J) (T : Module.End P (Finset (Fin n) → P))
    (x : Fin n → P) (K : Finset (Fin n) → P) (hK : ∀ J, D (K J) = T K J)
    (hc : ∑ m, x m • (T * o m - o m * T) K = ∑ m, D (x m) • o m K) (J : Finset (Fin n)) :
    D ((∑ m, x m • o m K) J) = T (∑ m, x m • o m K) J := by sorry
