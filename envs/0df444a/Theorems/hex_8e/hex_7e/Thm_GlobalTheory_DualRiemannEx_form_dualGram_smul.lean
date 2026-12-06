-- Prove2me | Theorems.hex_8e.hex_7e.Thm_GlobalTheory_DualRiemannEx_form_dualGram_smul
-- name    : GlobalTheory.DualRiemannEx.form_dualGram_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:31.679417+00:00
-- url     : https://prove2.me/theorems/8e7eb4e6-3d10-5ce5-9352-61ec7c0331f4
-- title:
--   Dual Riemann Ex: form dual Gram smul
-- statement:
--   The Dual Riemann Ex construction uses the form dual Gram smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDualRiemannOf.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDualRiemannOf.lean#L16-L23

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_05.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDualRiemannOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory.Twist (resM)
open GlobalTheory.LieVB (omega unitSec dUnit)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.DualRiemannEx

theorem GlobalTheory.DualRiemannEx.form_dualGram_smul {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.PosDef)
    {t : ℝ} (ht : 0 < t) (u v : n → ℂ) :
    form (dualGram ((t : ℂ) • H)) u v = (t : ℂ)⁻¹ * form (dualGram H) u v := by sorry
