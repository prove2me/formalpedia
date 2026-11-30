-- Prove2me | Theorems.hex_c5.hex_53.Thm_GlobalTheory_Published_DSExistsRecordModel_not_isDS_singular
-- name    : GlobalTheory.Published.DSExistsRecordModel.not_isDS_singular
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:57:17.193047+00:00
-- url     : https://prove2.me/theorems/c55385cd-589a-5f32-8f7b-8de3d4cb7c19
-- title:
--   DSExists Record Model: not is DS singular
-- statement:
--   The DSExists Record Model construction uses the not is DS singular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DsExistsOfDefinite.lean#L66-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DsExistsOfDefinite.lean#L66-L107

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

theorem GlobalTheory.Published.DSExistsRecordModel.not_isDS_singular {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin 2) (Fin 2) ℂ → (H →L[ℂ] H)) : ¬ IsDS (fun _ => true) (fun _ => 1 / 2) σ := by sorry
