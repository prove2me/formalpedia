-- Prove2me | Theorems.hex_92.hex_39.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameImage_coneEval_graphMap_95e540d7c5e1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameImage_coneEval_graphMap_95e540d7c5e1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:05.255411+00:00
-- url     : https://prove2.me/theorems/9239ce83-65b8-5521-9177-75bed55b874b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Image cone Eval graph Map 95e540d7c5e1: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Image cone Eval graph Map 95e540d7c5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Image cone Eval graph Map 95e540d7c5e1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Frame Image cone Eval graph Map 95e540d7c5e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameImage.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameImage.lean#L30-L41

import Mathlib
import Definitions.hex_02.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameImage
import Definitions.hex_e7.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameImage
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameImage
variable {D : ℕ} {Ω : Type} [Field Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameImage_coneEval_graphMap_95e540d7c5e1 (x : Ix κ → Ω) (e : Fin (D + 1) → Ix κ) (f : MRing (GlobalTheory (Fin (D + 1)))) :
    coneEval x (graphMap (coordIdeal ℤ x) (linForm (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1))) (projMat e))
        (rename (inrV (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1)))) f)) =
      coneMap ℤ (x ∘ e) (rename (fun q : Σ _ : Unit, Fin (D + 1) => q.2) f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjFrameImage».«coneEval_graphMap» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameImage_coneEval_graphMap_95e540d7c5e1
