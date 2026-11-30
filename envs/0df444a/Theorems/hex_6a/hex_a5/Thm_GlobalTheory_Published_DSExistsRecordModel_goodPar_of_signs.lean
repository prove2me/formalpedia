-- Prove2me | Theorems.hex_6a.hex_a5.Thm_GlobalTheory_Published_DSExistsRecordModel_goodPar_of_signs
-- name    : GlobalTheory.Published.DSExistsRecordModel.goodPar_of_signs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:57:10.58933+00:00
-- url     : https://prove2.me/theorems/6aa5f25c-7fff-5de3-8bd9-18a443c296ab
-- title:
--   DSExists Record Model: good Par of signs
-- statement:
--   The DSExists Record Model construction uses the good Par of signs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DsExistsOfDefinite.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DsExistsOfDefinite.lean#L14-L20

import Mathlib
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_24.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LowestRankThree_f0832d4281715cd2
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_d0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDefinite_9b8e3915dac6f7ef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DSExistsRecordModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Published.DSExistsRecordModel.goodPar_of_signs (n : ℕ) (ε : Fin n → Bool) :
    ∃ S : SPar, GoodPar n (Finset.univ.filter fun a => ε a = true).card
      (Finset.univ.filter fun a => ε a = false).card S := by sorry
