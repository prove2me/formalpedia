-- Prove2me | Theorems.hex_ae.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegAmple_unit_nonneg_942c40cb9a86
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegAmple_unit_nonneg_942c40cb9a86
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T00:05:35.984157+00:00
-- url     : https://prove2.me/theorems/ae879f38-da70-5cb3-8749-8810db27b75c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Ample unit nonneg 942c40cb9a86: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Ample unit nonneg 942c40cb9a86
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Ample unit nonneg 942c40cb9a86 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Deg Ample unit nonneg 942c40cb9a86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegAmple.lean#L35-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenDegAmple.lean#L35-L57

import Mathlib
import Definitions.hex_f9.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegAmple
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_07.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMultiDegreePositive
import Definitions.hex_99.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegTwist
import Definitions.hex_5f.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntersectionRecursion
import Definitions.hex_8f.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegAmple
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegAmple
open GroundTheory.Heights₂.Heights.NumbersDVR

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegAmple_unit_nonneg_942c40cb9a86 {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
    [∀ k, Fintype (ι k)] (e : ℕ) : ∀ q : Ideal (MRing ι F), NumbersDVR.IsMultiProjPrime q →
    ringKrullDim (MRing ι F ⧸ q) = ((e + Fintype.card K : ℕ) : WithBot ℕ∞) →
    ∀ r : Fin e → K, 0 ≤ intNum F q (fun j => _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.unitDeg (r j)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenDegAmple».«unit_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenDegAmple_unit_nonneg_942c40cb9a86
