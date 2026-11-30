-- Prove2me | Theorems.hex_84.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_nefOnF_mono_33973b77b9a2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_nefOnF_mono_33973b77b9a2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:02:49.021652+00:00
-- url     : https://prove2.me/theorems/8424109a-bb76-427f-b69c-af4d7ff4496a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel nef On F mono 33973b77b9a2: P2 M Ground Theory Heights  Heights Hilbert Samuel nef On F mono 33973b77b9a2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel nef On F mono 33973b77b9a2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel nef On F mono 33973b77b9a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKleimanScheme.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKleimanScheme.lean#L15-L18

import Mathlib
import Definitions.hex_54.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKleimanScheme
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
import Definitions.hex_a9.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsLast
import Definitions.hex_c3.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsSide
import Definitions.hex_55.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsExtra
import Definitions.hex_42.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKleimanScheme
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_nefOnF_mono_33973b77b9a2 {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {I : IFamily F ι} {V Q : Ideal (MRingOver F ι)} {α : K → ℤ} (hN : KH.NefOnF I V α) (hVQ : V ≤ Q) :
    KH.NefOnF I Q α := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«nefOnF_mono» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_nefOnF_mono_33973b77b9a2
