-- Prove2me | Theorems.hex_72.hex_a0.Thm_Formalism_MainNotions_Inhab_val_le_one_iff
-- name    : Formalism.MainNotions.Inhab.val_le_one_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:47:47.750814+00:00
-- url     : https://prove2.me/theorems/72a056e5-5c70-55c2-b341-fc5c78d5fd7e
-- title:
--   Inhab: val le one iff
-- statement:
--   The Inhab construction uses the val le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraVal.lean#L9-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraVal.lean#L9-L87

import Definitions.hex_f5.hex_71.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNch
import Definitions.hex_74.hex_1b.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraVal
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain IsLocalRing

theorem Formalism.MainNotions.Inhab.val_le_one_iff {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (w : HeightOneSpectrum R) {B FB : Type*} [CommRing B] [IsLocalRing B] [Field FB] [Algebra B FB]
    (hinj : Function.Injective (algebraMap B FB)) (f : K →+* FB)
    (h1 : ∀ x : R, x ∈ w.asIdeal → ∃ y ∈ maximalIdeal B, algebraMap B FB y = f (algebraMap R K x))
    (h3 : ∀ x : R, x ∉ w.asIdeal → ∃ y : Bˣ, algebraMap B FB y = f (algebraMap R K x)) (x : K) :
    w.valuation K x ≤ 1 ↔ f x ∈ (algebraMap B FB).range := by sorry
