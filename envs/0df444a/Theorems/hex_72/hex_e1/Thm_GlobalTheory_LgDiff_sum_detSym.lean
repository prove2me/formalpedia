-- Prove2me | Theorems.hex_72.hex_e1.Thm_GlobalTheory_LgDiff_sum_detSym
-- name    : GlobalTheory.LgDiff.sum_detSym
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:41:43.7181+00:00
-- url     : https://prove2.me/theorems/72e113dd-e081-5dc0-8829-55a4317f97c3
-- title:
--   Lg Diff: sum det Sym
-- statement:
--   The Lg Diff construction uses the sum det Sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGreenDifferenceDeterminantLe.lean#L41-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGreenDifferenceDeterminantLe.lean#L41-L49

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_7b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsLogGrNormSubLe
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_ProjVar_Var_HasVal_sum
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (Dw : Datum H)

theorem GlobalTheory.LgDiff.sum_detSym (a : ℕ → Bool) (R : Option ℝ) (τ : E →+* ℂ) (Φ : Sym E → ℝ) :
    ((detSym Dw a R τ).sum fun b n => (n : ℝ) * Φ b) =
      ∑ i ∈ Finset.range (Dw.p + Dw.q), (if i < Dw.p then Φ (a, R, .inl (τ, i))
        else -Φ (a, R, .inl (conjEmb τ, Dw.p + Dw.q - 1 - i))) := by sorry
