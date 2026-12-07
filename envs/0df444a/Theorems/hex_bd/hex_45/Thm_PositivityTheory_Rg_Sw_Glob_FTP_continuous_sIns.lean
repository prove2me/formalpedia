-- Prove2me | Theorems.hex_bd.hex_45.Thm_PositivityTheory_Rg_Sw_Glob_FTP_continuous_sIns
-- name    : PositivityTheory.Rg.Sw.Glob.FTP.continuous_sIns
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:34.592198+00:00
-- url     : https://prove2.me/theorems/bd451a55-028b-594d-b9ce-9b89147aae77
-- title:
--   FTP: continuous s Ins
-- statement:
--   The FTP construction uses the continuous s Ins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ContinuousInsT.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ContinuousInsT.lean#L99-L102

import Definitions.hex_83.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PsiEqOfFin
import Definitions.hex_f3.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FibFact
import Definitions.hex_59.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocCellT
import Definitions.hex_92.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ContinuousInsT
import Theorems.hex_89.hex_db.Thm_Formalism_IndefR_Eqv_continuous_glueA
import Theorems.hex_82.hex_31.Thm_Formalism_IndefR_Eqv_continuous_psiT
import Theorems.hex_e4.hex_6e.Thm_Formalism_IndefR_Eqv_continuous_splitInv
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.StdUnn
open Formalism.IndefR.Eqv (psiT psiT_sigR psiT_inclR thetaC eq_thetaC glueA splitInv psiT_glueA finPart_glueA ae_ext'
  continuous_glueA continuous_splitInv continuous_psiT)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.FTP
open Classical
variable {D : D7} {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.FTP.continuous_sIns (τ : D.what₂.Tau) (fr : Matrix (Fin m) (Fin m) ℂ) :
    Continuous (sIns (D := D) (n := n) τ fr) := by sorry
