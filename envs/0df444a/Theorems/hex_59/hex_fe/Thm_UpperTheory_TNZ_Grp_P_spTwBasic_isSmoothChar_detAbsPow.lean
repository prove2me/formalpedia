-- Prove2me | Theorems.hex_59.hex_fe.Thm_UpperTheory_TNZ_Grp_P_spTwBasic_isSmoothChar_detAbsPow
-- name    : UpperTheory.TNZ.Grp.P_spTwBasic.isSmoothChar_detAbsPow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:26:51.774726+00:00
-- url     : https://prove2.me/theorems/59fe605e-6327-561c-bcb0-d25ebb9b5ff7
-- title:
--   P sp Tw Basic: is Smooth Char det Abs Pow
-- statement:
--   The P sp Tw Basic construction uses the is Smooth Char det Abs Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpTwBasic.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpTwBasic.lean#L13-L14

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_cd.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpTwBasic
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_spTwBasic
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.P_spTwBasic.isSmoothChar_detAbsPow (N : ℕ) (s : ℂ) : IsSmoothChar (detChar (Fin N) (absPow k s)) := by sorry
