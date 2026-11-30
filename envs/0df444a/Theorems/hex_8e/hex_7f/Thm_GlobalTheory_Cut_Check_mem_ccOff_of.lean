-- Prove2me | Theorems.hex_8e.hex_7f.Thm_GlobalTheory_Cut_Check_mem_ccOff_of
-- name    : GlobalTheory.Cut.Check.mem_ccOff_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:41:36.623597+00:00
-- url     : https://prove2.me/theorems/8e7f075f-7518-4d2f-84e1-a16b17720657
-- title:
--   Check: mem cc Off of
-- statement:
--   The Check construction uses the mem cc Off of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MatKOSmulOne.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MatKOSmulOne.lean#L43-L45

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Check
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {D : D7} (i : D.nd.Loc)

theorem GlobalTheory.Cut.Check.mem_ccOff_of {Xs : Set (D.nd.X i)} {π : D.nd.X i} {f : D.nd.X i → D.nd.O i} (hf : f ∈ D.nd.T i)
    (h : ∀ x ∈ Xs, x ∉ D.nd.Z i → f x = 0) : f π ∈ ccOff i Xs π := by sorry
