-- Prove2me | Theorems.hex_b7.hex_4c.Thm_GlobalTheory_ArchLen_im_eq_on_span
-- name    : GlobalTheory.ArchLen.im_eq_on_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:13:47.33042+00:00
-- url     : https://prove2.me/theorems/b74cac7d-e13f-5be0-9f10-af4c71640bfd
-- title:
--   Arch Len: im eq on span
-- statement:
--   The Arch Len construction uses the im eq on span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormRsmulRight.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/HermFormRsmulRight.lean#L40-L53

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramePeriodsAlongIsotropicFlowAndBlockChangeStatement
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorantStatement
import Definitions.hex_08.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormRsmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open scoped Classical
open GlobalTheory GlobalTheory.ArchLen

theorem GlobalTheory.ArchLen.im_eq_on_span {g : ℕ} (Hm Hm' : Matrix (Fin g) (Fin g) ℂ)
    (A B A' B' : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ)) (S : Set (Fin g → ℂ))
    (h : ∀ z ∈ S, ∀ w ∈ S, (hermForm Hm' (A' z) (B' w)).im = (hermForm Hm (A z) (B w)).im) :
    ∀ z ∈ Submodule.span ℝ S, ∀ w ∈ Submodule.span ℝ S,
      (hermForm Hm' (A' z) (B' w)).im = (hermForm Hm (A z) (B w)).im := by sorry
