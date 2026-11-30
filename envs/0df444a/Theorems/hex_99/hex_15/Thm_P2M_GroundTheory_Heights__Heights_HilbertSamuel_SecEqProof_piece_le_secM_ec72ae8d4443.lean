-- Prove2me | Theorems.hex_99.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_piece_le_secM_ec72ae8d4443
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_piece_le_secM_ec72ae8d4443
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:26:11.900106+00:00
-- url     : https://prove2.me/theorems/991571d6-8777-57e9-b4bf-ea798217bf3c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof piece le sec M ec72ae8d4443: P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof piece le sec M ec72ae8d4443
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof piece le sec M ec72ae8d4443 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sec Eq Proof piece le sec M ec72ae8d4443 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L158-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecEq.lean#L158-L170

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_piece_le_secM_ec72ae8d4443 (y : (Σ k, ι k) → Ω) {a : K → ℕ} {N : ℕ} (e : Mono ι a ≃ Fin (N + 1)) (τ : ℕ) {s : Ω}
    (hs : s ∈ (Kleiman.coordGraded ℤ (svPt y e)).piece (τ : ℤ)) : s ∈ secM y (fun k => τ * a k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SecEqProof».«piece_le_secM» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_piece_le_secM_ec72ae8d4443
