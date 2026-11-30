-- Prove2me | Theorems.hex_bd.hex_73.Thm_GlobalTheory_SUVol_exp_twist_eq
-- name    : GlobalTheory.SUVol.exp_twist_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:36:23.092207+00:00
-- url     : https://prove2.me/theorems/bd7305e1-6392-4b04-93c7-22986d641de8
-- title:
--   SUVol: exp twist eq
-- statement:
--   The SUVol construction uses the exp twist eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L119-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDensityOfImmersion.lean#L119-L127

import Mathlib
import Definitions.hex_da.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompactDualHaar_372789bc53a272b8
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol
open MeasureTheory Filter Topology Matrix Metric Set
open scoped ENNReal NNReal
variable {r : ℕ}
variable {H : Matrix (Fin r) (Fin r) ℂ}

theorem GlobalTheory.SUVol.exp_twist_eq (hH : H.det ≠ 0) {X : Matrix (Fin r) (Fin r) ℂ}
    (h : (NormedSpace.exp X)ᵀ * H * (NormedSpace.exp X).map (starRingEnd ℂ) = H) :
    NormedSpace.exp (twist H X) = NormedSpace.exp X := by sorry
