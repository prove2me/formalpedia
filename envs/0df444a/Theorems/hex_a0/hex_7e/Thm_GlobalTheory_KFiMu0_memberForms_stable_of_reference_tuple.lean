-- Prove2me | Theorems.hex_a0.hex_7e.Thm_GlobalTheory_KFiMu0_memberForms_stable_of_reference_tuple
-- name    : GlobalTheory.KFiMu0.memberForms_stable_of_reference_tuple
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:43:55.486641+00:00
-- url     : https://prove2.me/theorems/a07e6131-e2ad-5ebb-bd5f-4d3daf07751b
-- title:
--   KFi Mu0: member Forms stable of reference tuple
-- statement:
--   The KFi Mu0 construction uses the member Forms stable of reference tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemberFormsStableOfReferenceTuple.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemberFormsStableOfReferenceTuple.lean#L43-L46

import Mathlib
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberFormsStableOfReferenceTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical
open GlobalTheory GlobalTheory.KFiMu0

theorem GlobalTheory.KFiMu0.memberForms_stable_of_reference_tuple : ∀ (D : D7) (T : TwForms D) (u : D.what₂.Word), ∀ i < D.R.m,
    (∀ φ ∈ (T.fm u D.what₂.mu0).Fi i, (D.chTw u D.what₂.mu0).K i φ ∈ (T.fm u D.what₂.mu0).Fi (i + 1)) →
    ∀ φ ∈ (D.fm u).Fi i, (D.mem u).C.K i φ ∈ (D.fm u).Fi (i + 1) := by sorry
