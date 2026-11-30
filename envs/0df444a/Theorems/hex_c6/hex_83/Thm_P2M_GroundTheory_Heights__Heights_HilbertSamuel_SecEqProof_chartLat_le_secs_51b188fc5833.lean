-- Prove2me | Theorems.hex_c6.hex_83.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_chartLat_le_secs_51b188fc5833
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_chartLat_le_secs_51b188fc5833
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:24:53.048607+00:00
-- url     : https://prove2.me/theorems/c683c1f0-7f47-576d-8c3b-26c5874681ca
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof chart Lat le secs 51b188fc5833: P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof chart Lat le secs 51b188fc5833
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof chart Lat le secs 51b188fc5833 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof chart Lat le secs 51b188fc5833 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L123-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L123-L156

import Mathlib
import Definitions.hex_70.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecEq
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_6e.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUpperNormalisation
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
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
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SecEqProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K] [∀ k, DecidableEq (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_chartLat_le_secs_51b188fc5833 (y : (Σ k, ι k) → Ω) {a : K → ℕ} (ha : ∀ k, 1 ≤ a k) {N : ℕ}
    (e : Mono ι a ≃ Fin (N + 1)) (τ : ℕ) {s : Ω} (hs : s ∈ chartLat y (fun k => (a k : ℤ)) τ) :
    s ∈ (Kleiman.twistSys ℤ (svPt y e) (τ : ℤ)).secs := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SecEqProof».«chartLat_le_secs» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_chartLat_le_secs_51b188fc5833
