-- Prove2me | Theorems.hex_5c.hex_ae.Thm_GlobalTheory_FrameDeg_form_eq_of_re_diag
-- name    : GlobalTheory.FrameDeg.form_eq_of_re_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:53:21.561097+00:00
-- url     : https://prove2.me/theorems/5cae7af7-2b72-5f4c-b2c7-562f4efbac67
-- title:
--   Frame Deg: form eq of re diag
-- statement:
--   The Frame Deg construction uses the form eq of re diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianLatticeDegreeEqNegLogFrameHeight.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianLatticeDegreeEqNegLogFrameHeight.lean#L16-L40

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_26.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeDegreeEqNegLogFrameHeight
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
noncomputable section
open GlobalTheory GlobalTheory.FrameDeg

theorem GlobalTheory.FrameDeg.form_eq_of_re_diag {K V : Type} [Field K] [AddCommGroup V] [Module K V] (σ : K →+* ℂ)
    (F G : V → V → ℂ)
    (hFa : ∀ x y z, F x (y + z) = F x y + F x z) (hGa : ∀ x y z, G x (y + z) = G x y + G x z)
    (hFs : ∀ (a : K) x y, F x (a • y) = σ a * F x y) (hGs : ∀ (a : K) x y, G x (a • y) = σ a * G x y)
    (hFc : ∀ x y, starRingEnd ℂ (F x y) = F y x) (hGc : ∀ x y, starRingEnd ℂ (G x y) = G y x)
    (hd : ∀ x, (F x x).re = (G x x).re) (ha : ∃ a : K, (σ a).im ≠ 0) (x y : V) : F x y = G x y := by sorry
