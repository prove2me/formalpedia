-- Prove2me | Theorems.hex_7a.hex_37.Thm_GlobalTheory_ExpCoord_pderiv_lin
-- name    : GlobalTheory.ExpCoord.pderiv_lin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:21:02.771858+00:00
-- url     : https://prove2.me/theorems/7a3722cf-79e6-5ac3-9cbf-361b2e9ec568
-- title:
--   Exp Coord: pderiv lin
-- statement:
--   The Exp Coord construction uses the pderiv lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffDpolyNEqDerivAt0.lean#L181-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffDpolyNEqDerivAt0.lean#L181-L188

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLog
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_56.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffInvariantOperatorAlongMatrix
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_da.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffDpolyNEqDerivAt0
import Theorems.hex_9c.hex_16.Thm_GlobalTheory_FormalCalc_pderiv_subst
import Theorems.hex_eb.hex_96.Thm_GlobalTheory_FormalLog_pderiv_subst
import Theorems.hex_52.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_subst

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
open GlobalTheory GlobalTheory.ExpCoord
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj GlobalTheory.LawLog
open ReciprocityTheory.ChartRestriction.G.TB.LogPf (pderiv_subst)
variable {C : Type} [Field C] [CharZero C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
variable (L : LogFGL v d) {n : ℕ} {Λ : Type} [Fintype Λ] (β : Λ → Fin n → C) (w : Λ → Fin d → C)

theorem GlobalTheory.ExpCoord.pderiv_lin (l : Λ) (j : Fin n) (e : Fin d) :
    pderiv C l (lin β w j e) = MvPowerSeries.C (β l j * w l e) := by sorry
