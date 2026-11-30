-- Prove2me | Theorems.hex_67.hex_86.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_aeval_of_mem_cellMon_chart_b9afe629a8e4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_aeval_of_mem_cellMon_chart_b9afe629a8e4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:32:44.618317+00:00
-- url     : https://prove2.me/theorems/6786156a-3291-5d6f-9b97-e6c23a55708f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read aeval of mem cell Mon chart b9afe629a8e4: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read aeval of mem cell Mon chart b9afe629a8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read aeval of mem cell Mon chart b9afe629a8e4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read aeval of mem cell Mon chart b9afe629a8e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L191-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L191-L204

import Mathlib
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_7b.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpreadRead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenRead
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
variable {y}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_aeval_of_mem_cellMon_chart_b9afe629a8e4 {c : ∀ k, ι k} {t : MRingOver ℚ ι} (ht : t ∈ KH.cellMon ℚ (chartCell c).1)
    {e : K → ℕ} (he : IsMultiHomog t e) : aeval y t = ∏ k, y ⟨k, c k⟩ ^ e k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenRead».«aeval_of_mem_cellMon_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_aeval_of_mem_cellMon_chart_b9afe629a8e4
