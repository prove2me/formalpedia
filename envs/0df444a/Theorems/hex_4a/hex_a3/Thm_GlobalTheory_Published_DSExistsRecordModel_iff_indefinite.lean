-- Prove2me | Theorems.hex_4a.hex_a3.Thm_GlobalTheory_Published_DSExistsRecordModel_iff_indefinite
-- name    : GlobalTheory.Published.DSExistsRecordModel.iff_indefinite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:57:13.440153+00:00
-- url     : https://prove2.me/theorems/4aa34b81-a97e-5b5d-9a40-8b1a23f16e76
-- title:
--   DSExists Record Model: iff indefinite
-- statement:
--   The DSExists Record Model construction uses the iff indefinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DsExistsOfDefinite.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DsExistsOfDefinite.lean#L47-L60

import Mathlib
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_24.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LowestRankThree_f0832d4281715cd2
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_d0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDefinite_9b8e3915dac6f7ef
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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

theorem GlobalTheory.Published.DSExistsRecordModel.iff_indefinite : DiscreteSeriesExists ↔
    ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ), (∃ a b, ε a ≠ ε b) → Formalism.QuantumDeterminants.IsHCParam lam →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsDS ε lam σ := by sorry
