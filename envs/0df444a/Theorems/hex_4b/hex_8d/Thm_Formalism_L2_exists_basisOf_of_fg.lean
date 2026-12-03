-- Prove2me | Theorems.hex_4b.hex_8d.Thm_Formalism_L2_exists_basisOf_of_fg
-- name    : Formalism.L2.exists_basisOf_of_fg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:06:48.196243+00:00
-- url     : https://prove2.me/theorems/4b8db2d0-1c26-52d8-bdb7-f8dc8f627ea5
-- title:
--   L2: exists basis Of of fg
-- statement:
--   The L2 construction uses the exists basis Of of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L554-L594
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/Choice.lean#L554-L594

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}
variable (D : D7)

theorem Formalism.L2.exists_basisOf_of_fg (i : D.ntw.Tw) (j : ℕ) (b : Bool) (Sg : Set (D.nexp.Dat i j b))
    (hfg : (IntegralHeckeForms.Th D.nexp i j b Sg).FG) : ∃ S, IntegralHeckeForms.BasisOf D.nexp i j b Sg S := by sorry
