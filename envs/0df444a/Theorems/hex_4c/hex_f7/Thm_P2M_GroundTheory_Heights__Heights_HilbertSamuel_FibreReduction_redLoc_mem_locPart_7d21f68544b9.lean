-- Prove2me | Theorems.hex_4c.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_mem_locPart_7d21f68544b9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_mem_locPart_7d21f68544b9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:21.878455+00:00
-- url     : https://prove2.me/theorems/4cf77423-705e-465f-ad36-b1f450f8d9e1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Loc mem loc Part 7d21f68544b9: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Loc mem loc Part 7d21f68544
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Loc mem loc Part 7d21f68544b9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction red Loc mem loc Part 7d21f68544b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L152-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L152-L164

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_mem_locPart_7d21f68544b9 (I : ∀ k, Finset (ι k)) (a : K → ℤ)
    {x : LocalizedModule (KH.cellMon ℤ I) (MRingOver ℤ ι ⧸ GenOnFibres.idealOver y ℤ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℤ (GenOnFibres.idealOver y ℤ)) (KH.cellMon ℤ I) a) :
    redLoc y p I x ∈
      KH.locPart ι (KH.quotPart (ZMod p) (GenOnFibres.idealOver y (ZMod p))) (KH.cellMon (ZMod p) I) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«redLoc_mem_locPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_redLoc_mem_locPart_7d21f68544b9
