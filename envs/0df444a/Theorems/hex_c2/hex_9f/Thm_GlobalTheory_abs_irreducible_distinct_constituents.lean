-- Prove2me | Theorems.hex_c2.hex_9f.Thm_GlobalTheory_abs_irreducible_distinct_constituents
-- name    : GlobalTheory.abs_irreducible_distinct_constituents
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:37:39.725405+00:00
-- url     : https://prove2.me/theorems/c29f7ee1-d767-4b2d-adbd-3b6991c887aa
-- title:
--   Global Theory: abs irreducible distinct constituents
-- statement:
--   The Global Theory construction uses the abs irreducible distinct constituents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleDistinctConstituents.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AbsIrreducibleDistinctConstituents.lean#L9-L12

import Mathlib
import Definitions.hex_74.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CoefficientCompatibilityOf
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_31.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrrDistinctConstituentsAfterExtensionStatement
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleDistinctConstituents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory

theorem GlobalTheory.abs_irreducible_distinct_constituents : ∀ (D : D7), SumRepresentations.Conclusion41 D → GlobalTheory.SplitCoef.OSplit D → ∀ (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), GoodR D.nd i r → AbsIrreducibleDistinct D i r := by sorry
