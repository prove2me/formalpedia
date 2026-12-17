-- Prove2me | Theorems.hex_91.hex_34.Thm_GlobalTheory_LgDiff_abs_lgOf_detSym_sub_le_gen
-- name    : GlobalTheory.LgDiff.abs_lgOf_detSym_sub_le_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:43:59.03761+00:00
-- url     : https://prove2.me/theorems/9134069f-111d-5fbc-9a14-c6b6686b4ec6
-- title:
--   Lg Diff: abs lg Of det Sym sub le gen
-- statement:
--   The Lg Diff construction uses the abs lg Of det Sym sub le gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGreenDifferenceDeterminantLe.lean#L124-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGreenDifferenceDeterminantLe.lean#L124-L151

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_7b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsLogGrNormSubLe
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {Z : Model Xo c (algebraMap (𝓞 c.F) c.F)}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)

theorem GlobalTheory.LgDiff.abs_lgOf_detSym_sub_le_gen (hB : HTBoundSt) (τ : E →+* ℂ) (T : Finset ℕ) (v : HeightOneSpectrum (𝓞 F))
    (ε : Ext v) (y : AlgPt Y.Y) (hp : (resP v).Prime) :
    |lgOf Y (detSym Dw (ArIn.ind T) none τ) v ε y - lgOf Y (detSym Dw (fun _ => false) none τ) v ε y| ≤
      if resP v ∈ T then |Real.log (ε.w (resP v)) / Real.log (resP v)| *
        (((Dw.p + Dw.q : ℕ) : ℝ) * (Real.log (resP v) / ((resP v : ℝ) - 1) + vDiff E (resP v) * Real.log (resP v)))
      else 0 := by sorry
