-- Prove2me | Theorems.hex_5c.hex_ab.Thm_P2M_Formalism_L2_KerInert_RepFrame_mAt_apply_cast__1156b677680e
-- name    : P2M_Formalism_L2_KerInert_RepFrame_mAt_apply_cast__1156b677680e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:12:54.065959+00:00
-- url     : https://prove2.me/theorems/5cab251e-eb0d-5d6c-96a1-7c881b86a906
-- title:
--   P2 M Formalism L2 Ker Inert Rep Frame m At apply cast  1156b677680e: P2 M Formalism L2 Ker Inert Rep Frame m At apply cast  1156b677680e
-- statement:
--   The P2 M Formalism L2 Ker Inert Rep Frame m At apply cast  1156b677680e construction uses the P2 M Formalism L2 Ker Inert Rep Frame m At apply cast  1156b677680e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L575-L581
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L575-L581

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_69.hex_c9.Thm_Formalism_L2_G_Pend_mAt_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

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
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top Formalism.L2.KerInert.K1
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp Frm invF zOfX tw mAt rank_eq mAt_mul Pi Qi)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {p : ℕ} [Fact p.Prime] (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : Formalism.L2.G.Pend.CEmbC X.G)

theorem P2M_Formalism_L2_KerInert_RepFrame_mAt_apply_cast__1156b677680e (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v))
    (Q : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) (a : Fin ((X.Pj j).m + 1))
    (y : Fin (NN X.G.P.m X.t j)) :
    (letI := wittFractionAlgebraCp p
     letI := Formalism.L2.G.Pend.algKfC E.toCEmb
     mAt X ℂ_[p] j v s Q y (Fin.cast (rank_eq X j) a)) = twE X E v s (Q (Fin.cast (rank_eq X j).symm y) a) := by sorry

alias «Formalism».«L2».«KerInert».«RepFrame».«mAt_apply_cast'» := P2M_Formalism_L2_KerInert_RepFrame_mAt_apply_cast__1156b677680e
