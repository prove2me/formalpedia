-- Prove2me | Theorems.hex_78.hex_70.Thm_GlobalTheory_OnTies_RunData_exists_full_eq_iff
-- name    : GlobalTheory.OnTies.RunData.exists_full_eq_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:19:03.888423+00:00
-- url     : https://prove2.me/theorems/78704085-13e7-5211-a9cf-0be0bbff9ae6
-- title:
--   Run Data: exists full eq iff
-- statement:
--   The Run Data construction uses the exists full eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TiedRecordExistsOfActionPin.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TiedRecordExistsOfActionPin.lean#L41-L42

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_d3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRepIsLevAct
import Definitions.hex_b0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TiedRecordExistsOfActionPin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OnTies
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}

theorem GlobalTheory.OnTies.RunData.exists_full_eq_iff (J : CoreJ D) (T : Full D) : (∃ r : RunData J, r.full = T) ↔ T.J = J := by sorry
