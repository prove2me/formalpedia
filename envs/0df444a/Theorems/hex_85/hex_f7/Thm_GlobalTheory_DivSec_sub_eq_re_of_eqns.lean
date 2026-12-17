-- Prove2me | Theorems.hex_85.hex_f7.Thm_GlobalTheory_DivSec_sub_eq_re_of_eqns
-- name    : GlobalTheory.DivSec.sub_eq_re_of_eqns
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:38:23.187402+00:00
-- url     : https://prove2.me/theorems/85f749c7-6dd1-5245-bd1c-b760c85deb24
-- title:
--   Div Sec: sub eq re of eqns
-- statement:
--   The Div Sec construction uses the sub eq re of eqns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothRatioOfLocalGenerators.lean#L15-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothRatioOfLocalGenerators.lean#L15-L73

import Mathlib
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPotentialPullback
import Definitions.hex_33.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointsNonemptyDenseVariety
import Definitions.hex_a4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothRatioOfLocalGenerators
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DivSec

theorem GlobalTheory.DivSec.sub_eq_re_of_eqns : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (σ : F →+* ℂ) (C : Closeds Y.X) (n : Pts Y σ → ℝ) (V V' : Y.X.affineOpens) (t : Γ(Y.X, V.1)) (t' : Γ(Y.X, V'.1)) (f f' : Pts Y σ → ℝ), (∃ y : Y.X, y ∉ C) → (Scheme.IdealSheafData.vanishingIdeal C).ideal V = Ideal.span {t} → (Scheme.IdealSheafData.vanishingIdeal C).ideal V' = Ideal.span {t'} → (Y.an σ).SmoothOn (ptsIn Y.str σ V.1) f → (Y.an σ).SmoothOn (ptsIn Y.str σ V'.1) f' → (∀ z ∈ ptsIn Y.str σ V.1, n z ^ 2 = ‖ev Y.str σ V.1 t z‖ ^ 2 * Real.exp (-f z)) → (∀ z ∈ ptsIn Y.str σ V'.1, n z ^ 2 = ‖ev Y.str σ V'.1 t' z‖ ^ 2 * Real.exp (-f' z)) → ∀ y₀ ∈ ptsIn Y.str σ V.1 ∩ ptsIn Y.str σ V'.1, ∃ W : Set (Pts Y σ), IsOpen W ∧ y₀ ∈ W ∧ ∃ G : Pts Y σ → ℂ, (Y.an σ).HoloOn W G ∧ ∀ z ∈ W ∩ ptsIn Y.str σ V.1 ∩ ptsIn Y.str σ V'.1, f z - f' z = (G z).re := by sorry
