-- Prove2me | Theorems.hex_98.hex_9f.Thm_Formalism_L2_TiedDataSK_kernel_frame_at_infinity
-- name    : Formalism.L2.TiedDataSK.kernel_frame_at_infinity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:48:39.44339+00:00
-- url     : https://prove2.me/theorems/989f5c89-901e-58a1-a4c7-f3b3f5ade191
-- title:
--   Tied Data SK: kernel frame at infinity
-- statement:
--   The Tied Data SK construction uses the kernel frame at infinity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ClassSK.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ClassSK.lean#L33-L40

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_61.hex_14.Def_Formalism_LocalToGlobal_ClassSK
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Matrix Formalism.UG
open Formalism Formalism.L2
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC}

theorem Formalism.L2.TiedDataSK.kernel_frame_at_infinity {ex : Extra D L hT Gi Gl K Y cX} (T : TiedDataSK ex) (u : D.what₂.Word) (i : ℕ) (hi : i ≤ D.R.m)
    (y : (D.mem u).C.Y i) (τ : D.what₂.Tau) :
    (T.ker.O u D.what₂.mu0).frm i (Herm.yCast D u i y) τ =
      Forms.atInf (Forms.embT D) (T.crd u i hi).1 τ * (Forms.eYS (T.cols.forms u) i hi y).1 τ := by sorry
