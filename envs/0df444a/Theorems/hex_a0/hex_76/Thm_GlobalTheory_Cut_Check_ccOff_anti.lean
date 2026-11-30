-- Prove2me | Theorems.hex_a0.hex_76.Thm_GlobalTheory_Cut_Check_ccOff_anti
-- name    : GlobalTheory.Cut.Check.ccOff_anti
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:26:44.628229+00:00
-- url     : https://prove2.me/theorems/a076fe22-14c7-5a82-a712-51ef5ec79947
-- title:
--   Check: cc Off anti
-- statement:
--   The Check construction uses the cc Off anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MatKOSmulOne.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MatKOSmulOne.lean#L64-L67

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

theorem GlobalTheory.Cut.Check.ccOff_anti {Xs Xs' : Set (D.nd.X i)} (h : Xs ⊆ Xs') (π : D.nd.X i) : ccOff i Xs' π ≤ ccOff i Xs π := by sorry
