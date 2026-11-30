-- Prove2me | Theorems.hex_b2.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redRing_mem_quotPart_fdbcdf0528f9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redRing_mem_quotPart_fdbcdf0528f9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:20:04.975802+00:00
-- url     : https://prove2.me/theorems/b2f7a261-cead-552e-adff-08e7faf49e2d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Ring mem quot Part fdbcdf0528f9: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Ring mem quot Part fdbcdf
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Ring mem quot Part fdbcdf0528f9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Ring mem quot Part fdbcdf0528f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L140-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L140-L150

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (p : ℕ)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redRing_mem_quotPart_fdbcdf0528f9 (c : K → ℤ) {m : MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ}
    (hm : m ∈ KH.quotPart ℤ (GenOnFibres.idealOver y ℤ) c) :
    redRing y p m ∈ KH.quotPart (ZMod p) (GenOnFibres.idealOver y (ZMod p)) c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«redRing_mem_quotPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redRing_mem_quotPart_fdbcdf0528f9
