-- Prove2me | Theorems.hex_a0.hex_cd.Thm_GlobalTheory_Published_DSExistsModel_lowest_integral
-- name    : GlobalTheory.Published.DSExistsModel.lowest_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:56:22.915957+00:00
-- url     : https://prove2.me/theorems/a0cdb6ea-e8b7-5948-9bb6-8bfd11d3adf8
-- title:
--   DSExists Model: lowest integral
-- statement:
--   The DSExists Model construction uses the lowest integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/LowestRankThree.lean#L141-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/LowestRankThree.lean#L141-L149

import Mathlib
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_24.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LowestRankThree_f0832d4281715cd2
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DSExistsModel

theorem GlobalTheory.Published.DSExistsModel.lowest_integral {N : ℕ} (ε : Fin N → Bool) (lam : Fin N → ℝ)
    (h : ∀ a, ∃ m : ℤ, lam a - ((N : ℝ) - 1) / 2 = (m : ℝ)) (a : Fin N) :
    ∃ m : ℤ, (lam + rhoN ε - rhoC ε) a = (m : ℝ) := by sorry
