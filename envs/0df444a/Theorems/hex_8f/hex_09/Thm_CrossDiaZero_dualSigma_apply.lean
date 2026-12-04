-- Prove2me | Theorems.hex_8f.hex_09.Thm_CrossDiaZero_dualSigma_apply
-- name    : CrossDiaZero.dualSigma_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:37:32.501763+00:00
-- url     : https://prove2.me/theorems/8f09f835-a5c1-5789-91fd-3b62e4c1f8ca
-- title:
--   Cross Dia Zero: dual Sigma apply
-- statement:
--   The Cross Dia Zero construction uses the dual Sigma apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CrossDiagonalMatching/DualSigmaApply.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CrossDiagonalMatching/DualSigmaApply.lean#L19-L21

import Definitions.hex_bb.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnkLkLocP
import Definitions.hex_ec.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DualSigmaApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrossDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open NumberField IsDedekindDomain Matrix

theorem CrossDiaZero.dualSigma_apply {K V W : Type} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (φ : W ≃ₗ[K] V) (tv : V) (tw : W) (h : φ tw = tv) (x : {x : Module.Dual K V // x tv = 1}) (w : W) :
    (dualSigma φ tv tw h x).1 w = x.1 (φ w) := by sorry
