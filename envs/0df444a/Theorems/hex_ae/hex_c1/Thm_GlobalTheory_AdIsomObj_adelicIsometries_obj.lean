-- Prove2me | Theorems.hex_ae.hex_c1.Thm_GlobalTheory_AdIsomObj_adelicIsometries_obj
-- name    : GlobalTheory.AdIsomObj.adelicIsometries_obj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:21:09.291822+00:00
-- url     : https://prove2.me/theorems/aec10064-d092-568c-b2b1-64647fe98408
-- title:
--   Ad Isom Obj: adelic Isometries obj
-- statement:
--   The Ad Isom Obj construction uses the adelic Isometries obj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicIsometriesObj.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicIsometriesObj.lean#L11-L12

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIsometries
import Definitions.hex_b9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIsometriesObj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdIsomObj

theorem GlobalTheory.AdIsomObj.adelicIsometries_obj (D : D7) : GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents.AdelicIsometries D := by sorry
