-- Prove2me | Theorems.hex_5a.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_aeval_smul_of_isMultiHomog_645d263f6335
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_aeval_smul_of_isMultiHomog_645d263f6335
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:17:42.546801+00:00
-- url     : https://prove2.me/theorems/5a6f9cbf-9e9a-5d99-9a2a-4c504ccc6599
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio aeval smul of is Multi Homog 645d263f6335: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio aeval s
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio aeval smul of is Multi Homog 645d263f6335 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Fibre Ratio aeval smul of is Multi Homog 645d263f6335 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphFibreRatio.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphFibreRatio.lean#L28-L33

import Mathlib
import Definitions.hex_52.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphFibreRatio
import Definitions.hex_cb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockGraphFibreRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockGraphFibreRatio
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_aeval_smul_of_isMultiHomog_645d263f6335 {Ω : Type} [Field Ω] (v : (Σ k, ι k) → Ω) (s : K → Ω) {f : MRing ι}
    {d : K → ℕ} (hf : IsMultiHomog f d) :
    aeval (fun p => s p.1 * v p) f = (∏ k, s k ^ d k) * aeval v f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockGraphFibreRatio».«aeval_smul_of_isMultiHomog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_aeval_smul_of_isMultiHomog_645d263f6335
