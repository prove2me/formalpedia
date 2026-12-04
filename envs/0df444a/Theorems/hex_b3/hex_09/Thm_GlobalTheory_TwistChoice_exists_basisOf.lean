-- Prove2me | Theorems.hex_b3.hex_09.Thm_GlobalTheory_TwistChoice_exists_basisOf
-- name    : GlobalTheory.TwistChoice.exists_basisOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:46:26.880474+00:00
-- url     : https://prove2.me/theorems/b309015c-1c39-50ac-b5db-9cc74621d3bb
-- title:
--   Twist Choice: exists basis Of
-- statement:
--   The Twist Choice construction uses the exists basis Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivMapLattice.lean#L188-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivMapLattice.lean#L188-L210

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_b1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCharDescent
import Definitions.hex_23.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivMapLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X) (E : IntegralHeckeForms.ExpDat Y)

theorem GlobalTheory.TwistChoice.exists_basisOf (i : X.Tw) (j : ℕ) (b : Bool) (Sg : Set (Y.Dat i j b)) (h : (IntegralHeckeForms.Th Y i j b Sg).FG) :
    ∃ S : Finset (Y.Dat i j b), IntegralHeckeForms.BasisOf Y i j b Sg S := by sorry
