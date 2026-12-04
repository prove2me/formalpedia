-- Prove2me | Theorems.hex_5f.hex_57.Thm_PositivityTheory_Rg_Sw_Glob_EmbP_JR_map_psiT
-- name    : PositivityTheory.Rg.Sw.Glob.EmbP.JR_map_psiT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:57:45.529717+00:00
-- url     : https://prove2.me/theorems/5f573c42-544c-501f-9551-fd7e9e7410a6
-- title:
--   Emb P: JR map psi T
-- statement:
--   The Emb P construction uses the JR map psi T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ContinuousAtMN.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/ContinuousAtMN.lean#L60-L62

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_e7.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ContinuousAtMN
import Theorems.hex_89.hex_db.Thm_Formalism_IndefR_Eqv_continuous_glueA
import Theorems.hex_e4.hex_6e.Thm_Formalism_IndefR_Eqv_continuous_splitInv
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_28.hex_7a.Thm_GlobalTheory_UnitarySplit_mat_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.EmbP
open Formalism.IndefR.Eqv (glueA splitInv psiT psiT_glueA finPart_glueA mat_ext psiT_sigR finPart_sigR psiT_inclR
  finPart_inclR continuous_glueA continuous_splitInv thetaC eq_thetaC)
variable (D : D7) {N : ℕ}
open Classical

theorem PositivityTheory.Rg.Sw.Glob.EmbP.JR_map_psiT (τ : D.what₂.Tau) (J : Matrix (Fin N) (Fin N) D.host.E) :
    (JR (AF D.host.F) J).map (psiT D τ) = J.map (tauE D τ) := by sorry
