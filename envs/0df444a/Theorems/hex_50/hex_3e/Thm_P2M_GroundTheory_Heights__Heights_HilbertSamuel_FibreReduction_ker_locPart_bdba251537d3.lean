-- Prove2me | Theorems.hex_50.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ker_locPart_bdba251537d3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ker_locPart_bdba251537d3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:19:28.997136+00:00
-- url     : https://prove2.me/theorems/503e31fc-e5c0-5f22-ad2b-f4fb1ea6b031
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction ker loc Part bdba251537d3: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction ker loc Part bdba251537d3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction ker loc Part bdba251537d3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction ker loc Part bdba251537d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L288-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L288-L345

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
variable {y p}
variable (y)
variable (p)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ker_locPart_bdba251537d3 [Fact p.Prime] (hP : IsMultiHomogIdeal (mCoordIdeal y)) (I : ∀ k, Finset (ι k)) (a : K → ℤ)
    {x : LocalizedModule (KH.cellMon ℤ I) (MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℤ (GenOnFibres.idealOver y ℤ)) (KH.cellMon ℤ I) a)
    (h0 : redLoc y p I x = 0) :
    ∃ x' ∈ KH.locPart ι (KH.quotPart ℤ (GenOnFibres.idealOver y ℤ)) (KH.cellMon ℤ I) a, x = (p : ℤ) • x' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«ker_locPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ker_locPart_bdba251537d3
