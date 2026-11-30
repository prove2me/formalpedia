-- Prove2me | Theorems.hex_c4.hex_ee.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_PlaceBelowAllPowers_AllPowers_aux__c816bb36f90d
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_PlaceBelowAllPowers_AllPowers_aux__c816bb36f90d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:56:05.889937+00:00
-- url     : https://prove2.me/theorems/c4ee94f4-17ee-4aae-ad3d-c2a6855cb8c7
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Place Below All Powers All Powers aux  c816bb36f90d: P2 M Global Theory Indefinite Row Side Full Hecke Place Below All Powers All Powers aux  c816bb36
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Place Below All Powers All Powers aux  c816bb36f90d construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Place Below All Powers All Powers aux  c816bb36f90d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/PlaceBelowAllPowers.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/PlaceBelowAllPowers.lean#L99-L103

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

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_PlaceBelowAllPowers_AllPowers_aux__c816bb36f90d {D : Formalism.BasicNotions.D7} {bkP : Formalism.MainNotions.BlochKatoReduction.BK D} {E : XD D} {N0 : D.ntw.Tw → ℕ}
    (h : AllPowers D bkP E N0) : Formalism.MainNotions.IntegralHeckeForms.aux₃ D bkP E N0 := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«PlaceBelowAllPowers».«AllPowers».«aux₃» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_PlaceBelowAllPowers_AllPowers_aux__c816bb36f90d
