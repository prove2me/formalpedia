-- Prove2me | Theorems.hex_5f.hex_7f.Thm_Formalism_MainNotions_RadialRuleConsequences_Adm_of_AdmF
-- name    : Formalism.MainNotions.RadialRuleConsequences.Adm_of_AdmF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:44:18.257354+00:00
-- url     : https://prove2.me/theorems/5f7fd833-4c03-5f3d-ae3c-7dbb5da1745c
-- title:
--   Radial Rule Consequences: Adm of Adm F
-- statement:
--   The Radial Rule Consequences construction uses the Adm of Adm F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialLemmaE.lean#L294-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialLemmaE.lean#L294-L300

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Polynomial
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRuleConsequences
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR

theorem Formalism.MainNotions.RadialRuleConsequences.Adm_of_AdmF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) {CB Co Cd Cv C1 C2 Cs c C₁ : ℝ}
    (hA : AdmF Fm CB Co Cd Cv C1 C2 Cs c C₁) (x : ℝ) (i : Fm.Ix x) : admitted (Fm.D x i) CB Co Cd Cv C1 C2 Cs c C₁ := by sorry
