-- Prove2me | Theorems.hex_a7.hex_1d.Thm_GlobalTheory_T_star_finiteAddChar_div_nat_eq_exp_trace
-- name    : GlobalTheory.T.star_finiteAddChar_div_nat_eq_exp_trace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:13:29.353211+00:00
-- url     : https://prove2.me/theorems/a71d9041-6327-5200-b413-6ef5de1164de
-- title:
--   T: star finite Add Char div nat eq exp trace
-- statement:
--   The T construction uses the star finite Add Char div nat eq exp trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarFiniteAddCharDivNatEqExpTraceStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarFiniteAddCharDivNatEqExpTraceStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarFiniteAddCharDivNatEqExpTrace
import Definitions.hex_3f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OtherInstanceCharacterEqPsiSymmetricArgument
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedFiniteCharacterInverseExpTrace
import Definitions.hex_76.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarFiniteAddCharDivNatEqExpTraceStatement
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.star_finiteAddChar_div_nat_eq_exp_trace : ∀ (D : D7) (X : HidaSetting D) (α : 𝓞 D.host.E), star (X.psiEf (divN X.B.I X.B.g (Formalism.UG.inclE (F := X.B.I.F) (Formalism.MainNotions.S.Af X.B.I.F) (X.ιE.symm (α : D.host.E))))) = Complex.exp (2 * Real.pi * Complex.I * ((Algebra.intTrace ℤ (𝓞 D.host.E) α : ℤ) : ℂ) / ((X.B.g : ℕ) : ℂ)) := by sorry
