-- Prove2me | Theorems.hex_4f.hex_b9.Thm_GlobalTheory_LgDiff_abs_lnStep_sub_le
-- name    : GlobalTheory.LgDiff.abs_lnStep_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:19:58.921477+00:00
-- url     : https://prove2.me/theorems/4fb9fcfe-0227-552b-94a1-f8c4c5ba5317
-- title:
--   Lg Diff: abs ln Step sub le
-- statement:
--   The Lg Diff construction uses the abs ln Step sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGreenDifferenceDeterminantLe.lean#L85-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGreenDifferenceDeterminantLe.lean#L85-L110

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_7b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsLogGrNormSubLe
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.HTFrame
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal Limits
open GlobalTheory GlobalTheory.LgDiff
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.LgDiff.abs_lnStep_sub_le (hB : HTBoundSt) (Z : Model Xo c (algebraMap (𝓞 c.F) c.F)) (p : ℕ) [hp : Fact p.Prime]
    (x : Sp ℂ_[p] ⟶ Z.X) (u : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Sp (DualNumber ℂ_[p]) ⟶ Z.t.G.left))
    (τ : E →+* ℂ) (k : ℕ) :
    |lnStep Z.t x u p true (.inl (τ, k)) - lnStep Z.t x u p false (.inl (τ, k))| ≤
      Real.log p / ((p : ℝ) - 1) + vDiff E p * Real.log p := by sorry
