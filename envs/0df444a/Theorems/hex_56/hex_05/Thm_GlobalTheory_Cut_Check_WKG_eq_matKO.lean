-- Prove2me | Theorems.hex_56.hex_05.Thm_GlobalTheory_Cut_Check_WKG_eq_matKO
-- name    : GlobalTheory.Cut.Check.WKG_eq_matKO
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:03:16.938961+00:00
-- url     : https://prove2.me/theorems/5605e961-7058-459d-ae4e-ddf7a6296164
-- title:
--   Check: WKG eq mat KO
-- statement:
--   The Check construction uses the WKG eq mat KO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MatKOSmulOne.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MatKOSmulOne.lean#L35-L38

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
variable {O : Type} [CommRing O] [IsDomain O] {k : ℕ}

theorem GlobalTheory.Cut.Check.WKG_eq_matKO {Γ : Type} [Group Γ] (M : Γ →* Matrix (Fin k) (Fin k) O) (g : Γ) (x : KOG O k) :
    WKG M g x = matKO (M g) x := by sorry
