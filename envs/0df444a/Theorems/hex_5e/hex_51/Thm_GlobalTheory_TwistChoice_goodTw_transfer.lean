-- Prove2me | Theorems.hex_5e.hex_51.Thm_GlobalTheory_TwistChoice_goodTw_transfer
-- name    : GlobalTheory.TwistChoice.goodTw_transfer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:17:48.450711+00:00
-- url     : https://prove2.me/theorems/5e51d4ba-13eb-5cc7-8274-10ac85a8b20d
-- title:
--   Twist Choice: good Tw transfer
-- statement:
--   The Twist Choice construction uses the good Tw transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistDataAgreeAcrossCoefficients.lean#L82-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TwistDataAgreeAcrossCoefficients.lean#L82-L122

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

theorem GlobalTheory.TwistChoice.goodTw_transfer {D D' : D7} {N : NData D.R D.host D.what₂} {N' : NData D'.R D'.host D'.what₂}
    {X : NTw D.R D.host D.what₂ D.LL0 N} {X' : NTw D'.R D'.host D'.what₂ D'.LL0 N'}
    {Y : NExp D.R D.host D.what₂ D.LL0 N X} {Y' : NExp D'.R D'.host D'.what₂ D'.LL0 N' X'}
    (h1 : SameGalois N N') (h2 : TwistDataAgreeAcrossCoefficients X X') (h3 : SameForms Y Y')
    {B : BlochKatoReduction.Gen.BKPh X} {B' : BlochKatoReduction.Gen.BKPh X'} (hB : HEq B.br B'.br) (hY : B.ex = Y) (hY' : B'.ex = Y')
    {E : IntegralHeckeForms.ExpDat Y} {E' : IntegralHeckeForms.ExpDat Y'} (hE : HEq E.Dat0 E'.Dat0) {N0 : X.Tw → ℕ} {N0' : X'.Tw → ℕ} (hN : HEq N0 N0')
    {i : X.Tw} {i' : X'.Tw} (hi : HEq i i') (e : ℝ)
    {S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b)} {S' : ∀ (j : ℕ) (b : Bool), Finset (Y'.Dat i' j b)} (hS : HEq S S')
    {A Q : Finset (PlE D.host)} {A' Q' : Finset (PlE D'.host)} (hA : HEq A A') (hQ : HEq Q Q') (k : ℕ)
    {ψ : X.RCG i Q →* (X.Ok i k)ˣ} {ψ' : X'.RCG i' Q' →* (X'.Ok i' k)ˣ} (hψ : HEq ψ ψ')
    (h : IntegralHeckeForms.GoodTw Y B E N0 i e S A Q k ψ) : IntegralHeckeForms.GoodTw Y' B' E' N0' i' e S' A' Q' k ψ' := by sorry
