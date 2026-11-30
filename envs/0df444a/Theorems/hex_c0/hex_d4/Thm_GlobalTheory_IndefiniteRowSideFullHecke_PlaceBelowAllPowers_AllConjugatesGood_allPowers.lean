-- Prove2me | Theorems.hex_c0.hex_d4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceBelowAllPowers_AllConjugatesGood_allPowers
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers.AllConjugatesGood.allPowers
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:08:57.001578+00:00
-- url     : https://prove2.me/theorems/c0d4ea73-35f2-5446-ab75-b5352267a899
-- title:
--   All Conjugates Good: all Powers
-- statement:
--   The All Conjugates Good construction uses the all Powers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/PlaceBelowAllPowers.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/PlaceBelowAllPowers.lean#L93-L97

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_ae.hex_b5.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PlaceBelowAllPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers
open Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (Y : NExp D.R D.host D.what₂ D.LL0 N X) (bkP : Formalism.MainNotions.BlochKatoReduction.Gen.BKPh X) (E : ExpDat Y)
variable {Y bkP E}

theorem GlobalTheory.IndefiniteRowSideFullHecke.PlaceBelowAllPowers.AllConjugatesGood.allPowers {D : Formalism.BasicNotions.D7} {bkP : Formalism.MainNotions.BlochKatoReduction.BK D} {E : XD D} {N0 : D.ntw.Tw → ℕ}
    (h : AllConjugatesGood D bkP E N0) : AllPowers D bkP E N0 := by sorry
