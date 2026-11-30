-- Prove2me | Theorems.hex_ba.hex_bd.Thm_UpperTheory_N_LocRes_vdeg_le
-- name    : UpperTheory.N.LocRes.vdeg_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:21:33.27511+00:00
-- url     : https://prove2.me/theorems/babd8045-5128-4320-a862-90a3bd21b27e
-- title:
--   Loc Res: vdeg le
-- statement:
--   The Loc Res construction uses the vdeg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LocRes.lean#L50-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LocRes.lean#L50-L65

import Mathlib
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Definitions.hex_f2.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N UpperTheory.N.LocRes
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.N.LocRes.vdeg_le (K : FinExt l) {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    padicValNat l (Module.finrank ℚ_[l] ↥(Ks K m)) - padicValNat l (Module.finrank ℚ_[l] ↥(Ks K s)) ≤ m := by sorry
