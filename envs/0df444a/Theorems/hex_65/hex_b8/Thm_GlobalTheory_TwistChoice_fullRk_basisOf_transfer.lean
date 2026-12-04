-- Prove2me | Theorems.hex_65.hex_b8.Thm_GlobalTheory_TwistChoice_fullRk_basisOf_transfer
-- name    : GlobalTheory.TwistChoice.fullRk_basisOf_transfer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:48:08.966144+00:00
-- url     : https://prove2.me/theorems/65b81281-5c24-5e79-92d6-08d59b1aec18
-- title:
--   Twist Choice: full Rk basis Of transfer
-- statement:
--   The Twist Choice construction uses the full Rk basis Of transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistDataAgreeAcrossCoefficients.lean#L127-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistDataAgreeAcrossCoefficients.lean#L127-L158

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
import Definitions.hex_69.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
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
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem GlobalTheory.TwistChoice.fullRk_basisOf_transfer {D D' : D7} {N : NData D.R D.host D.what₂} {N' : NData D'.R D'.host D'.what₂}
    {X : NTw D.R D.host D.what₂ D.LL0 N} {X' : NTw D'.R D'.host D'.what₂ D'.LL0 N'}
    {Y : NExp D.R D.host D.what₂ D.LL0 N X} {Y' : NExp D'.R D'.host D'.what₂ D'.LL0 N' X'}
    (h1 : SameGalois N N') (h2 : TwistDataAgreeAcrossCoefficients X X') (h3 : SameForms Y Y')
    {E : IntegralHeckeForms.ExpDat Y} {E' : IntegralHeckeForms.ExpDat Y'} (hE : HEq E.Dat0 E'.Dat0)
    {i : X.Tw} {i' : X'.Tw} (hi : HEq i i') (j : ℕ) (b : Bool)
    {S : Finset (Y.Dat i j b)} {S' : Finset (Y'.Dat i' j b)} (hS : HEq S S')
    (h : IntegralHeckeForms.FullRk Y E i j b (IntegralHeckeForms.SgJ Y E i j b) ∧ IntegralHeckeForms.BasisOf Y i j b (IntegralHeckeForms.SgJ Y E i j b) S) :
    IntegralHeckeForms.FullRk Y' E' i' j b (IntegralHeckeForms.SgJ Y' E' i' j b) ∧ IntegralHeckeForms.BasisOf Y' i' j b (IntegralHeckeForms.SgJ Y' E' i' j b) S' := by sorry
