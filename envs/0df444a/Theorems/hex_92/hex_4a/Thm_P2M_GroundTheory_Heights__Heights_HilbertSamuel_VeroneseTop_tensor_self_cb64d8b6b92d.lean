-- Prove2me | Theorems.hex_92.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_tensor_self_cb64d8b6b92d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_tensor_self_cb64d8b6b92d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:42.333928+00:00
-- url     : https://prove2.me/theorems/924a5adb-ea0c-56ab-bc85-16033911efdd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top tensor self cb64d8b6b92d: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top tensor self cb64d8b6b92d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top tensor self cb64d8b6b92d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Top tensor self cb64d8b6b92d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseTop.lean#L118-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseTop.lean#L118-L173

import Mathlib
import Definitions.hex_fe.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseGraph
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_53.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIMultilin
import Definitions.hex_3f.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseTop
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseTop

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_tensor_self_cb64d8b6b92d {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {F : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ} (hF : IsIntersectionFamily F)
    {P : Ideal (MRing ι)} {n : ℕ} (hP : IsArithVar P n) {T : HermLine ι} (hT : IsSmoothHerm T) :
    F P n (fun _ => T.tensor T) = 2 ^ n * F P n (fun _ => T) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseTop».«tensor_self» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseTop_tensor_self_cb64d8b6b92d
