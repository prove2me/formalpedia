-- Prove2me | Theorems.hex_d5.hex_25.Thm_Formalism_L2_KerInert_JetsModel_eisenstein_invariants_algebraic
-- name    : Formalism.L2.KerInert.JetsModel.eisenstein_invariants_algebraic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:02:39.727381+00:00
-- url     : https://prove2.me/theorems/d525ccd2-b1b7-5761-b359-dba8eca13975
-- title:
--   Jets Model: eisenstein invariants algebraic
-- statement:
--   The Jets Model construction uses the eisenstein invariants algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/JetsModel.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/JetsModel.lean#L14-L22

import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Definitions.hex_5a.hex_3e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneDatumExistence
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_cc.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_JetsModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.JetsModel
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric

theorem Formalism.L2.KerInert.JetsModel.eisenstein_invariants_algebraic (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) :
    g2 (lamOf D cc δ) ∈ Qbar ∧ g3 (lamOf D cc δ) ∈ Qbar := by sorry
