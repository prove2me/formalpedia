-- Prove2me | Theorems.hex_ab.hex_77.Thm_UpperTheory_log_ratio_metrics_adapted
-- name    : UpperTheory.log_ratio_metrics_adapted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:28:48.592998+00:00
-- url     : https://prove2.me/theorems/ab7781d6-474a-56c0-bce5-cc37f7470712
-- title:
--   Upper Theory: log ratio metrics adapted
-- statement:
--   The Upper Theory construction uses the log ratio metrics adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LogRatioMetricsAdapted.lean#L60-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LogRatioMetricsAdapted.lean#L60-L72

import Mathlib
import Definitions.hex_0f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolAdapted
import Definitions.hex_ea.hex_d6.Def_Development_AutomorphicArithmetic_DivisorFrames_LogRatioMetricsAdapted
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open CategoryTheory AlgebraicGeometry GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
open GlobalTheory.MatDeriv GlobalTheory.GradedNorm Matrix
open scoped ComplexOrder
open GlobalTheory.ShFam.Hor GlobalTheory.HermFrame GlobalTheory.Toroidal

theorem UpperTheory.log_ratio_metrics_adapted :
    OnCore fun D O x P => ∀ (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (ch : GlobalTheory.AlgChart (O.var c).str σ (O.var c).dim) (U : Set (GlobalTheory.CxPts (O.var c).str σ)) (g : ∀ p : GlobalTheory.CxPts (O.var c).str σ, (O.Φ.C c).FrameAt p), GlobalTheory.BdGram.IsHolAdapted O ch U g →
      ∀ y ∈ U, ∀ n : Letter O.S.Dw → ℤ, lnRatio (metsOf x O.Φ c none σ n) (refMet x O.Φ c σ n) y =
        (∑ z : Letter O.S.Dw, (n z : ℝ) * (Real.log (grSq (GlobalTheory.BdGram.gramIn O (x.hodge (embOf O.κ.e σ)) ch g z.1 (ch.e y)) z.2) - Real.log (grSq (GlobalTheory.BdGram.gramIn O (x.eigMet (embOf O.κ.e σ)) ch g z.1 (ch.e y)) z.2))) / 2 := by sorry
