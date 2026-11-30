-- Prove2me | Theorems.hex_6a.hex_b4.Thm_Formalism_MainNotions_LiftingTheory_lkd_pos
-- name    : Formalism.MainNotions.LiftingTheory.lkd_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:18:48.981521+00:00
-- url     : https://prove2.me/theorems/6ab49727-af08-524f-8fde-f8e0a7f1652d
-- title:
--   Lifting Theory: lkd pos
-- statement:
--   The Lifting Theory construction uses the lkd pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L16-L33

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.LiftingTheory.lkd_pos (P : LocPrime l) (LL : FinExt l) (x : ↥(OL LL)) (hx : ¬ IsUnit x) :
    0 < P.v LL (algebraMap ↥(OL LL) ↥LL.1 x) := by sorry
