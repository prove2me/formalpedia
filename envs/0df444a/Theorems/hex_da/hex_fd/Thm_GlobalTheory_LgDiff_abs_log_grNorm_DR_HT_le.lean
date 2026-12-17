-- Prove2me | Theorems.hex_da.hex_fd.Thm_GlobalTheory_LgDiff_abs_log_grNorm_DR_HT_le
-- name    : GlobalTheory.LgDiff.abs_log_grNorm_DR_HT_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:18:52.759151+00:00
-- url     : https://prove2.me/theorems/dafdbde5-b8db-5216-9ff5-e2d9682eb91d
-- title:
--   Lg Diff: abs log gr Norm DR HT le
-- statement:
--   The Lg Diff construction uses the abs log gr Norm DR HT le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGreenDifferenceDeterminantLe.lean#L58-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGreenDifferenceDeterminantLe.lean#L58-L83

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

theorem GlobalTheory.LgDiff.abs_log_grNorm_DR_HT_le (hB : HTBoundSt) (Z : Model Xo c (algebraMap (𝓞 c.F) c.F)) (p : ℕ) [hp : Fact p.Prime]
    (x : Sp ℂ_[p] ⟶ Z.X) {m : ℕ} (u : Fin m → (Sp (DualNumber ℂ_[p]) ⟶ Z.t.G.left)) (i : Fin m) :
    |Real.log (grNorm Z.t x (latDR Z.t x) u i) - Real.log (grNorm Z.t x (latHT Z.t p x) u i)| ≤
      Real.log p * (1 / ((p : ℝ) - 1)) := by sorry
