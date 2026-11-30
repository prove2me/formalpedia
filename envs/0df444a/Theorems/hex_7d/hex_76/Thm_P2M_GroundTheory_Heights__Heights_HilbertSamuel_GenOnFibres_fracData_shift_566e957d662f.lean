-- Prove2me | Theorems.hex_7d.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_fracData_shift_566e957d662f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_fracData_shift_566e957d662f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:14:30.029088+00:00
-- url     : https://prove2.me/theorems/7d762d4f-94fd-5aac-bbd8-f8affd7ef9f1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres frac Data shift 566e957d662f: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres frac Data shift 566e957d662f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres frac Data shift 566e957d662f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres frac Data shift 566e957d662f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L158-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L158-L176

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
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_fracData_shift_566e957d662f (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {s : Ω} (b : K → ℤ) {e : K → ℕ}
    {F : MRing ι} (h : FracData y c (s * ∏ k, y ⟨k, c k⟩ ^ (-b k)) 0 e F) :
    FracData y c s b (e + fun k => (-b k).toNat) (F * cmon c fun k => (b k).toNat) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«fracData_shift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_fracData_shift_566e957d662f
