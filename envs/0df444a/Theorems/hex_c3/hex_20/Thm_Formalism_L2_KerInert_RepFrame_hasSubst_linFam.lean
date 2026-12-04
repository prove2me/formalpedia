-- Prove2me | Theorems.hex_c3.hex_20.Thm_Formalism_L2_KerInert_RepFrame_hasSubst_linFam
-- name    : Formalism.L2.KerInert.RepFrame.hasSubst_linFam
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:55:07.586067+00:00
-- url     : https://prove2.me/theorems/c3201b7d-5617-50a2-aff0-5d041bfc94a7
-- title:
--   Rep Frame: has Subst lin Fam
-- statement:
--   The Rep Frame construction uses the has Subst lin Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L21-L23

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_4c.hex_e3.Thm_Formalism_L2_G_Pend_hasSubst_invF
import Theorems.hex_e3.hex_1f.Thm_Formalism_L2_G_Pend_kapOf_injective
import Theorems.hex_c3.hex_f7.Thm_Formalism_L2_G_Pend_subst_lin
import Theorems.hex_c8.hex_2a.Thm_Formalism_L2_KerInert_Loc_hasSubst_resFam
import Theorems.hex_fc.hex_c3.Thm_Formalism_L2_KerInert_Loc_resFam_apply
import Theorems.hex_8f.hex_bb.Thm_Formalism_L2_KerInert_Loc_resV_eq_subst
import Theorems.hex_98.hex_6d.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_subst_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top Formalism.L2.KerInert.K1 Formalism.L2.KerInert.Rep
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp OcC Frm thA thFOf invF zOfX tw mAt rank_eq kapOf kapOf_injective subst_lin hasSubst_invF)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.KerInert.Loc (resFam resFam_apply hasSubst_resFam resV_eq_subst)
variable {σ τ : Type} {K : Type} [Field K]

theorem Formalism.L2.KerInert.RepFrame.hasSubst_linFam [Finite σ] [Fintype τ] (A : σ → τ → K) :
    MvPowerSeries.HasSubst (fun x => ∑ y, MvPowerSeries.C (A x y) * MvPowerSeries.X y : σ → MvPowerSeries τ K) := by sorry
