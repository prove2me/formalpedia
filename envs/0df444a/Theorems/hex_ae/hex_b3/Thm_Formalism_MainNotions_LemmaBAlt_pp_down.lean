-- Prove2me | Theorems.hex_ae.hex_b3.Thm_Formalism_MainNotions_LemmaBAlt_pp_down
-- name    : Formalism.MainNotions.LemmaBAlt.pp_down
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:16:37.750334+00:00
-- url     : https://prove2.me/theorems/aeb34665-9844-5633-8639-195852f35265
-- title:
--   Lemma BAlt: pp down
-- statement:
--   The Lemma BAlt construction uses the pp down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSumOfParts.lean#L79-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSumOfParts.lean#L79-L112

import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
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

theorem Formalism.MainNotions.LemmaBAlt.pp_down (D : Formalism.BasicNotions.D7) {N r K : ℕ} [NeZero r] [NeZero K] (LL : Letters (Fin N)) (B : Fin N → ℕ)
    (hK : N + r ≤ K) (L : List (PathInequality N))
    (x1 q1 : Fin (N + 1) → Fin r → ℤ) (x2 q2 : Fin (N + 1) → Fin K → ℤ)
    (hx : (∃ P : PPath (r + K) N LL B, P.mu = joinPT x1 x2) ∧ ∀ e ∈ L, e.Sat x1 x2)
    (h1 : ∃ b', ∃ P1 : PPath r N LL b', P1.mu = q1) (h2 : ∃ b'', ∃ P2 : PPath K N LL b'', P2.mu = q2)
    (hle1 : ∀ i, DomLE (q1 i) (x1 i)) (hle2 : ∀ i, DomLE (q2 i) (x2 i)) :
    (∃ P : PPath (r + K) N LL B, P.mu = joinPT q1 q2) ∧ ∀ e ∈ L, e.Sat q1 q2 := by sorry
