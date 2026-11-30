-- Prove2me | Theorems.hex_b7.hex_71.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_add_731519ef083f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_add_731519ef083f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:07:11.877439+00:00
-- url     : https://prove2.me/theorems/b771efac-8c8d-5953-aef3-5e6b318042c0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog add 731519ef083f: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog add 731519ef083f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog add 731519ef083f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres homog add 731519ef083f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L45-L51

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
variable {R : Type} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_add_731519ef083f {f g : MRingOver R ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f + g) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«homog_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_add_731519ef083f
