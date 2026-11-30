-- Prove2me | Theorems.hex_52.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evL_smul_420274c4dd10
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evL_smul_420274c4dd10
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:32:46.297361+00:00
-- url     : https://prove2.me/theorems/52324788-5ea6-5aba-8c9c-0adc2c3a2dca
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read ev L smul 420274c4dd10: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read ev L smul 420274c4dd10
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read ev L smul 420274c4dd10 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Read ev L smul 420274c4dd10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftSpreadRead.lean#L104-L108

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evL_smul_420274c4dd10 {T : Submonoid (MRingOver ℚ ι)} (hT : ∀ t ∈ T, aeval y t ≠ 0) (r : ℚ)
    (x : LocalizedModule T (MRingOver ℚ ι ⧸ KH.genIdeal y)) : evL y T (r • x) = r • evL y T x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenRead».«evL_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evL_smul_420274c4dd10
