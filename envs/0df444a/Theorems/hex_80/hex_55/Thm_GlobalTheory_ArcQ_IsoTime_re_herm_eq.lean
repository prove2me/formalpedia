-- Prove2me | Theorems.hex_80.hex_55.Thm_GlobalTheory_ArcQ_IsoTime_re_herm_eq
-- name    : GlobalTheory.ArcQ.IsoTime.re_herm_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:23:54.437854+00:00
-- url     : https://prove2.me/theorems/80554d1e-c56a-5d8f-b5c2-aa423dfb26c0
-- title:
--   Iso Time: re herm eq
-- statement:
--   The Iso Time construction uses the re herm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/EqZeroOfSumSq.lean#L67-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/EqZeroOfSumSq.lean#L67-L98

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_6b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorant
import Definitions.hex_fe.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfSumSq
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
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.IsoTime

theorem GlobalTheory.ArcQ.IsoTime.re_herm_eq {g : ℕ} {Λ : Type} (P : Λ → (Fin g → ℂ)) (hP : Submodule.span ℝ (Set.range P) = ⊤)
    (Hm Hm' : Matrix (Fin g) (Fin g) ℂ) (L : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ))
    (h : ∀ a b, (hermForm Hm' (L (P a)) (L (P b))).im = (hermForm Hm (P a) (P b)).im) (z : Fin g → ℂ) :
    (hermForm Hm' (L z) (L z)).re = (hermForm Hm z z).re := by sorry
