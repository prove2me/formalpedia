-- Prove2me | Theorems.hex_8a.hex_b5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LemmaAtAllGoodPlaces_GoodAll_goodTw
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LemmaAtAllGoodPlaces.GoodAll.goodTw
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:19:03.416463+00:00
-- url     : https://prove2.me/theorems/8ab54d02-311c-5f76-8e03-67d20329bc27
-- title:
--   Good All: good Tw
-- statement:
--   The Good All construction uses the good Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ReadingAllLemmas.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ReadingAllLemmas.lean#L76-L81

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_25.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ReadingAllLemmas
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LemmaAtAllGoodPlaces
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
  (bkP : BlochKatoReduction.Gen.BKPh X) (E : IntegralHeckeForms.ExpDat Y)
variable {Y bkP E}

theorem GlobalTheory.IndefiniteRowSideFullHecke.LemmaAtAllGoodPlaces.GoodAll.goodTw {N0 : X.Tw → ℕ} {i : X.Tw} {eps' : ℝ}
    {S : ∀ (j : ℕ) (b : Bool), Finset (Y.Dat i j b)} {A Q : Finset (PlE D.host)} {k' : ℕ}
    {ψ' : X.RCG i Q →* (X.Ok i k')ˣ} (h : GoodAll Y bkP E N0 i eps' S A Q k' ψ') :
    IntegralHeckeForms.GoodTw Y bkP E N0 i eps' S A Q k' ψ' := by sorry
