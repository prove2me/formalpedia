-- Prove2me | Theorems.hex_d9.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_locPart_eq_mk_b59ce0c99bf2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_locPart_eq_mk_b59ce0c99bf2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:46:55.153255+00:00
-- url     : https://prove2.me/theorems/d932ca72-f341-56a1-8c0c-f22281b8aa33
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section loc Part eq mk b59ce0c99bf2: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section loc Part eq mk b59ce0c99bf2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section loc Part eq mk b59ce0c99bf2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section loc Part eq mk b59ce0c99bf2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L68-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L68-L100

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {S : Type} [CommRing S] {V : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_locPart_eq_mk_b59ce0c99bf2 {T : Submonoid (MRingOver S ι)} {c : K → ℤ}
    {x : LocalizedModule T (MRingOver S ι ⧸ V)} (hx : x ∈ KH.locPart ι (KH.quotPart S V) T c) :
    ∃ (m : MRingOver S ι ⧸ V) (t : T) (β : K → ℕ), IsMultiHomog (t : MRingOver S ι) β ∧
      m ∈ KH.quotPart S V (c + fun k => (β k : ℤ)) ∧ x = LocalizedModule.mk m t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«locPart_eq_mk» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_locPart_eq_mk_b59ce0c99bf2
