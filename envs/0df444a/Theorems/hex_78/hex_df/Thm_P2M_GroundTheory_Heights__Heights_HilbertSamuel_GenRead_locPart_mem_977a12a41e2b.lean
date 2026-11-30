-- Prove2me | Theorems.hex_78.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_locPart_mem_977a12a41e2b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_locPart_mem_977a12a41e2b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:33:21.129926+00:00
-- url     : https://prove2.me/theorems/78df742c-778f-58dc-8460-08496cde7b7d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read loc Part mem 977a12a41e2b: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read loc Part mem 977a12a41e2b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read loc Part mem 977a12a41e2b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read loc Part mem 977a12a41e2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L206-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L206-L234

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_locPart_mem_977a12a41e2b {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {a : K → ℤ}
    {x : LocalizedModule (KH.cellMon ℚ (chartCell c).1) (MRingOver ℚ ι ⧸ KH.genIdeal y)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℚ (KH.genIdeal y)) (KH.cellMon ℚ (chartCell c).1) a) :
    evL y _ x * ∏ k, y ⟨k, c k⟩ ^ (-a k) ∈ chartRingQ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenRead».«locPart_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_locPart_mem_977a12a41e2b
