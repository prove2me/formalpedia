-- Prove2me | Theorems.hex_a0.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_subsingleton_loc_1a24d5a091bb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_subsingleton_loc_1a24d5a091bb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:06:52.544615+00:00
-- url     : https://prove2.me/theorems/a0e909b7-1852-56c3-899f-7ac380802615
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres subsingleton loc 1a24d5a091bb: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres subsingleton loc 1a24d5a091bb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres subsingleton loc 1a24d5a091bb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres subsingleton loc 1a24d5a091bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L354-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L354-L370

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_subsingleton_loc_1a24d5a091bb {I : ∀ k, Finset (ι k)} {k : K} {i : ι k} (hi : i ∈ I k) (hy : y ⟨k, i⟩ = 0) :
    Subsingleton (LocalizedModule (KH.cellMon S I) (MRingOver S ι ⧸ idealOver y S)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«subsingleton_loc» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_subsingleton_loc_1a24d5a091bb
