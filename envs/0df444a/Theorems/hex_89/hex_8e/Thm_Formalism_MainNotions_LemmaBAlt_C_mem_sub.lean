-- Prove2me | Theorems.hex_89.hex_8e.Thm_Formalism_MainNotions_LemmaBAlt_C_mem_sub
-- name    : Formalism.MainNotions.LemmaBAlt.C_mem_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:04:48.635607+00:00
-- url     : https://prove2.me/theorems/898e6a94-dd2e-5c8d-9f26-f37c4dc87b41
-- title:
--   Lemma BAlt: C mem sub
-- statement:
--   The Lemma BAlt construction uses the C mem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L45-L48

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
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}

theorem Formalism.MainNotions.LemmaBAlt.C_mem_sub (Sg : Subalgebra O (MvPolynomial σ (KK O))) (c : O) :
    (C (algebraMap O (KK O) c) : MvPolynomial σ (KK O)) ∈ Sg := by sorry
