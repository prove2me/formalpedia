-- Prove2me | Theorems.hex_c0.hex_5f.Thm_PI_NRL_trace_fix
-- name    : PI.NRL.trace_fix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T16:31:02.639008+00:00
-- url     : https://prove2.me/theorems/c05fa083-87b6-5f93-ab5b-5bd10d62a208
-- title:
--   NRL: trace fix
-- statement:
--   The NRL construction uses the trace fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/PreRowvec.lean#L67-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/PreRowvec.lean#L67-L94

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_a0.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_GlobalDual
import Definitions.hex_e5.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_PreRowvec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRL
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.NRL.trace_fix (Λ : Submodule (𝓞 E) S.V) (hint : IntLat Λ) {n : ℕ} (f : Fin n → S.V) (g : 𝓞 E)
    (htr : (∃ k : ℕ, (g : E) = 2 * (k : E) + 1) ∨ ∃ ω : 𝓞 E, (ω : E) + star (ω : E) = 1)
    (Z : Set (Fin n)) (t : Fin n → 𝓞 E) (v : S.V) (hv : v ∈ Λ)
    (hZ : ∀ c ∈ Z, S.hT v (f c) = 0) (hc : ∀ c ∉ Z, ∃ q : 𝓞 E, S.hT v (f c) = ((t c + g * q : 𝓞 E) : E)) :
    ∃ v' ∈ Λ, ∃ l : 𝓞 E, (l : E) + star (l : E) = -S.hT v' v' ∧ (∀ c ∈ Z, S.hT v' (f c) = 0) ∧
      ∀ c ∉ Z, ∃ q : 𝓞 E, S.hT v' (f c) = ((t c + g * q : 𝓞 E) : E) := by sorry
