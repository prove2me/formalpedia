-- Prove2me | Theorems.hex_4e.hex_2a.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Ex_ev_pow
-- name    : UpperTheory.V.Z.Tf.GlobalTraceComparison.Ex.ev_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:50:58.646077+00:00
-- url     : https://prove2.me/theorems/4e2a5fc1-89b2-5845-b5c4-a1b57efaf7e5
-- title:
--   Ex: ev pow
-- statement:
--   The Ex construction uses the ev pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/BindPow.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/BindPow.lean#L45-L48

import Definitions.hex_37.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_IsTransl
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_fd.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HeckeLocalBlock
import Definitions.hex_6f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcDefs
import Definitions.hex_a3.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_BindPow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_52.hex_87.Thm_GlobalTheory_InertParity_Ev_pow
import Theorems.hex_75.hex_cc.Thm_GlobalTheory_LFun_IsHeckeF_pow
import Theorems.hex_6a.hex_62.Thm_GlobalTheory_Mem_PosDirichlet_pow
import Theorems.hex_88.hex_7f.Thm_GlobalTheory_ToricDistribution_Corr_pow
import Theorems.hex_ba.hex_4d.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB.G8 (K2)
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Tf UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Z.Tf.GlobalTraceComparison.Ex
variable {ι κ : Type}

theorem UpperTheory.V.Z.Tf.GlobalTraceComparison.Ex.ev_pow (x : ι → ℂ) (e : Ex ι) (k : ℕ) : (e.pow k).ev x = e.ev x ^ k := by sorry
