-- Prove2me | Theorems.hex_7c.hex_e0.Thm_Formalism_MainNotions_LemmaBAlt_sigMat_apply
-- name    : Formalism.MainNotions.LemmaBAlt.sigMat_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:46:45.889585+00:00
-- url     : https://prove2.me/theorems/7ce0ed36-a087-4973-9f9f-2a723fbebd4f
-- title:
--   Lemma BAlt: sig Mat apply
-- statement:
--   The Lemma BAlt construction uses the sig Mat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L93-L94

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable (p f : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p f) O] {k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.sigMat_apply (g : Matrix (Fin k) (Fin k) (WF p f)) (s : ℤ) (a b : Fin k) :
    sigMat p f O g s a b = algebraMap O (KK O) (psiO p f O s (g a b)) := by sorry
