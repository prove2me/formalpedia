-- Prove2me | Theorems.hex_c0.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_mk_mem_locPart_df53c0e0f35b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_mk_mem_locPart_df53c0e0f35b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:29:25.236095+00:00
-- url     : https://prove2.me/theorems/c02b0ff3-9ed9-4f86-80a8-44049104418f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction mk mem loc Part df53c0e0f35b: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction mk mem loc Part df53c0e0f35b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction mk mem loc Part df53c0e0f35b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Reduction mk mem loc Part df53c0e0f35b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionComplex.lean#L132-L136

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_mk_mem_locPart_df53c0e0f35b {S : Type} [CommRing S] {V : Ideal (MRingOver S ι)} {T : Submonoid (MRingOver S ι)}
    {c : K → ℤ} {m : MRingOver S ι ⧸ V} {t : T} {e : K → ℕ} (ht : IsMultiHomog (t : MRingOver S ι) e)
    (hm : m ∈ KH.quotPart S V (c + fun k => (e k : ℤ))) :
    LocalizedModule.mk m t ∈ KH.locPart ι (KH.quotPart S V) T c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreReduction».«mk_mem_locPart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_mk_mem_locPart_df53c0e0f35b
