-- Prove2me | Theorems.hex_7d.hex_51.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_quotPart_mem_3baed0ba3a18
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_quotPart_mem_3baed0ba3a18
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:32:49.693469+00:00
-- url     : https://prove2.me/theorems/7d511828-e566-5e4e-be2f-1992366b730b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read quot Part mem 3baed0ba3a18: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read quot Part mem 3baed0ba3a18
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read quot Part mem 3baed0ba3a18 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read quot Part mem 3baed0ba3a18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L153-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L153-L168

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_quotPart_mem_3baed0ba3a18 (c : ∀ k, ι k) {d : K → ℤ} {m : MRingOver ℚ ι ⧸ KH.genIdeal y}
    (hm : m ∈ KH.quotPart ℚ (KH.genIdeal y) d) :
    evQ y m * ∏ k, y ⟨k, c k⟩ ^ (-d k) ∈ chartRingQ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenRead».«quotPart_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_quotPart_mem_3baed0ba3a18
