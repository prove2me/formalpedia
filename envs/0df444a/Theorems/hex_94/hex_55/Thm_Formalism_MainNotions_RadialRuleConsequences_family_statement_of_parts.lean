-- Prove2me | Theorems.hex_94.hex_55.Thm_Formalism_MainNotions_RadialRuleConsequences_family_statement_of_parts
-- name    : Formalism.MainNotions.RadialRuleConsequences.family_statement_of_parts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:57:12.801424+00:00
-- url     : https://prove2.me/theorems/945590aa-45ac-5893-9c05-03c361c27d26
-- title:
--   Radial Rule Consequences: family statement of parts
-- statement:
--   The Radial Rule Consequences construction uses the family statement of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialLemmaE.lean#L302-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialLemmaE.lean#L302-L305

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

theorem Formalism.MainNotions.RadialRuleConsequences.family_statement_of_parts {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) {CB Co Cd Cv C1 C2 Cs c C₁ Cg CI C0 CA : ℝ}
    (H : ∀ D : Formalism.BasicNotions.D7, Stmt D CB Co Cd Cv C1 C2 Cs c C₁ Cg CI C0 CA) :
    KudlaFamilyStatement Fm CB Co Cd Cv C1 C2 Cs c C₁ Cg CI C0 CA := by sorry
