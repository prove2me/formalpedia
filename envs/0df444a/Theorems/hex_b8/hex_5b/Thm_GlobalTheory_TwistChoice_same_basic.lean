-- Prove2me | Theorems.hex_b8.hex_5b.Thm_GlobalTheory_TwistChoice_same_basic
-- name    : GlobalTheory.TwistChoice.same_basic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:13:10.640154+00:00
-- url     : https://prove2.me/theorems/b85b5dd2-5f69-5866-acab-a4b2c43edd34
-- title:
--   Twist Choice: same basic
-- statement:
--   The Twist Choice construction uses the same basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistDataAgreeAcrossCoefficients.lean#L163-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistDataAgreeAcrossCoefficients.lean#L163-L203

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_23.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReadsAtOfCover
import Definitions.hex_69.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistDataAgreeAcrossCoefficients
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem GlobalTheory.TwistChoice.same_basic {D D' : D7} {N : NData D.R D.host D.what₂} {N' : NData D'.R D'.host D'.what₂}
    {X : NTw D.R D.host D.what₂ D.LL0 N} {X' : NTw D'.R D'.host D'.what₂ D'.LL0 N'}
    {Y : NExp D.R D.host D.what₂ D.LL0 N X} {Y' : NExp D'.R D'.host D'.what₂ D'.LL0 N' X'}
    (h1 : SameGalois N N') (h2 : TwistDataAgreeAcrossCoefficients X X') (h3 : SameForms Y Y') :
    X.Tw = X'.Tw ∧
    (Σ (i : X.Tw) (Q : Finset (PlE D.host)) (k : ℕ), X.RCG i Q →* (X.Ok i k)ˣ) =
      (Σ (i : X'.Tw) (Q : Finset (PlE D'.host)) (k : ℕ), X'.RCG i Q →* (X'.Ok i k)ˣ) ∧
    (∀ i j b, Finset (Y.Dat i j b)) = (∀ i j b, Finset (Y'.Dat i j b)) ∧
    (∀ (p : Σ (i : X.Tw) (Q : Finset (PlE D.host)) (k : ℕ), X.RCG i Q →* (X.Ok i k)ˣ)
      (p' : Σ (i : X'.Tw) (Q : Finset (PlE D'.host)) (k : ℕ), X'.RCG i Q →* (X'.Ok i k)ˣ), HEq p p' →
      HEq p.1 p'.1 ∧ HEq p.2.1 p'.2.1 ∧ p.2.2.1 = p'.2.2.1 ∧ HEq p.2.2.2 p'.2.2.2) ∧
    ∀ (i : X.Tw) (i' : X'.Tw), HEq i i' → X.l i = X'.l i' ∧
      (∀ (S : ∀ i j b, Finset (Y.Dat i j b)) (S' : ∀ i j b, Finset (Y'.Dat i j b)), HEq S S' →
        HEq (S i) (S' i') ∧ ∀ j b, HEq (S i j b) (S' i' j b)) ∧
      ∀ (a : FractionRing (X.O0 i)) (a' : FractionRing (X'.O0 i')), HEq a a' →
        ((∃ y ∈ IsLocalRing.maximalIdeal (X.O0 i), algebraMap (X.O0 i) (FractionRing (X.O0 i)) y = a) ↔
          ∃ y ∈ IsLocalRing.maximalIdeal (X'.O0 i'), algebraMap (X'.O0 i') (FractionRing (X'.O0 i')) y = a') := by sorry
