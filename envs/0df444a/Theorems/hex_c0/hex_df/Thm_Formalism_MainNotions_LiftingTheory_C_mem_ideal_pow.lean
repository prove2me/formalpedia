-- Prove2me | Theorems.hex_c0.hex_df.Thm_Formalism_MainNotions_LiftingTheory_C_mem_ideal_pow
-- name    : Formalism.MainNotions.LiftingTheory.C_mem_ideal_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:15:31.070618+00:00
-- url     : https://prove2.me/theorems/c0dfb16d-3910-59a3-a2a9-8f253c6533af
-- title:
--   Lifting Theory: C mem ideal pow
-- statement:
--   The Lifting Theory construction uses the C mem ideal pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3264-L3269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3264-L3269

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open PowerSeries
variable {O : Type} [CommRing O]

theorem Formalism.MainNotions.LiftingTheory.C_mem_ideal_pow (ϖ : O) (m : ℕ) (c : O) (hc : c ∈ Ideal.span {ϖ} ^ m) :
    C c ∈ (Ideal.span {C ϖ, X} : Ideal (PowerSeries O)) ^ m := by sorry
