-- Prove2me | Theorems.hex_a1.hex_1d.Thm_Formalism_MainNotions_CrystallineLiftingBounds_lifting_bounds_of_wach_theorem
-- name    : Formalism.MainNotions.CrystallineLiftingBounds.lifting_bounds_of_wach_theorem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:53:36.715248+00:00
-- url     : https://prove2.me/theorems/a11da21d-b3f4-5b5e-9577-6522e1320974
-- title:
--   Crystalline Lifting Bounds: lifting bounds of wach theorem
-- statement:
--   The Crystalline Lifting Bounds construction uses the lifting bounds of wach theorem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CrystallineLiftingBounds.lean#L125-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CrystallineLiftingBounds.lean#L125-L129

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingBounds
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations

theorem Formalism.MainNotions.CrystallineLiftingBounds.lifting_bounds_of_wach_theorem (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (C CA CB CK : ℝ) (h : Formalism.MainNotions.LiftingTheory.aux₃ D HW F C CA CB CK) :
    aux₃ D HW F CA CB CK := by sorry
