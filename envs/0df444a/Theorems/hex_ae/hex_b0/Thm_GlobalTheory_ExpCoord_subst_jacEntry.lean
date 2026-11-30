-- Prove2me | Theorems.hex_ae.hex_b0.Thm_GlobalTheory_ExpCoord_subst_jacEntry
-- name    : GlobalTheory.ExpCoord.subst_jacEntry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:21:38.614941+00:00
-- url     : https://prove2.me/theorems/aeb02f79-520d-530b-9ba3-f8cbe4950701
-- title:
--   Exp Coord: subst jac Entry
-- statement:
--   The Exp Coord construction uses the subst jac Entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffDpolyNEqDerivAt0.lean#L127-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffDpolyNEqDerivAt0.lean#L127-L152

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLog
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_56.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffInvariantOperatorAlongMatrix
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_da.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffDpolyNEqDerivAt0
import Theorems.hex_9c.hex_16.Thm_GlobalTheory_FormalCalc_pderiv_subst
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_eb.hex_96.Thm_GlobalTheory_FormalLog_pderiv_subst
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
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

theorem GlobalTheory.ExpCoord.subst_jacEntry (G : FGLaw C d) (L : LogFGL v d)
    (hL : ∀ a, L.F a = subst (twoVars C d) (G.F a)) {n : ℕ} {Λ : Type} [Finite Λ]
    (ψ : Fin n × Fin d → MvPowerSeries Λ C) (hψ : ∀ q, constantCoeff (ψ q) = 0) (j : Fin n) (k e : Fin d) :
    subst (fun i => ψ (j, i)) (GlobalTheory.LogJacobian.jacEntry L k e) =
      subst ψ (ev (n := n) ![pt C d j, 0] (pderiv C ((1 : Fin 2), k) (G.F e))) := by sorry
