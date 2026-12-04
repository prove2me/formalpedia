-- Prove2me | Theorems.hex_a8.hex_26.Thm_GlobalTheory_charpoly_span_and_hom_relations_of_admissible
-- name    : GlobalTheory.charpoly_span_and_hom_relations_of_admissible
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:53:43.923527+00:00
-- url     : https://prove2.me/theorems/a8261fee-ee53-5491-be15-b1c10afcf536
-- title:
--   Global Theory: charpoly span and hom relations of admissible
-- statement:
--   The Global Theory construction uses the charpoly span and hom relations of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharpolySpanAndHomRelationsOfAdmissible.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharpolySpanAndHomRelationsOfAdmissible.lean#L9-L10

import Mathlib
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Definitions.hex_0f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolySpanAndHomRelationsOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory

theorem GlobalTheory.charpoly_span_and_hom_relations_of_admissible : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i), TruncatedSeriesCountingIdentities.admG1 i r → LargeLevelLemmas.CharpolyCoeffsLemmaFamily i r ∧ LargeLevelLemmas.SpanQuotientLemma i r ρ π ∧ LargeLevelLemmas.HomRelationsLemmaAllChoices i r ρ π := by sorry
