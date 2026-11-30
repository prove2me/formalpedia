-- Prove2me | Theorems.hex_8a.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_mem_idealOver_578626039108
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_mem_idealOver_578626039108
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:17:37.803685+00:00
-- url     : https://prove2.me/theorems/8a07fde0-7aba-57e0-b88b-2a4c53a46c4c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres mem ideal Over 578626039108: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres mem ideal Over 578626039108
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres mem ideal Over 578626039108 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres mem ideal Over 578626039108 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L209-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L209-L213

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (S : Type) [CommRing S]
variable {y S}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_mem_idealOver_578626039108 {f : MRing ι} {d : K → ℕ} (hf : IsMultiHomog f d) (h0 : aeval y f = 0) :
    MvPolynomial.map (Int.castRingHom S) f ∈ idealOver y S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«mem_idealOver» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_mem_idealOver_578626039108
