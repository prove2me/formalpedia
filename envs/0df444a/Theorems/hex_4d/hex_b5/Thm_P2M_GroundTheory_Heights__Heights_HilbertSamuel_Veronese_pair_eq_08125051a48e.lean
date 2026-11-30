-- Prove2me | Theorems.hex_4d.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_pair_eq_08125051a48e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_pair_eq_08125051a48e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:27:55.128841+00:00
-- url     : https://prove2.me/theorems/4db58956-209c-5ee0-bb18-42ad2135316e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese pair eq 08125051a48e: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese pair eq 08125051a48e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese pair eq 08125051a48e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese pair eq 08125051a48e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecondVeronese.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecondVeronese.lean#L15-L35

import Mathlib
import Definitions.hex_66.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeronese
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_pair_eq_08125051a48e {D : ℕ} {i j k l : Fin (D + 1)} (hij : i ≤ j) (hkl : k ≤ l)
    (h : (Finsupp.single i 1 + Finsupp.single j 1 : Fin (D + 1) →₀ ℕ) = Finsupp.single k 1 + Finsupp.single l 1) :
    i = k ∧ j = l := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Veronese».«pair_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_pair_eq_08125051a48e
