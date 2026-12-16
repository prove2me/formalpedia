-- Prove2me | Theorems.hex_7a.hex_0b.Thm_GlobalTheory_FrameB_vOf_blk
-- name    : GlobalTheory.FrameB.vOf_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:51:21.496568+00:00
-- url     : https://prove2.me/theorems/7a0b2f0c-e3ec-5ab4-86e3-fbd4d39f08a7
-- title:
--   Frame B: v Of blk
-- statement:
--   The Frame B construction uses the v Of blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L387-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L387-L398

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Finset
noncomputable section
open GlobalTheory GlobalTheory.FrameB
open Formalism.L2.KerInert.SecondKernelHermitian
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {D : Formalism.BasicNotions.D7} (Kc : Type) [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc]
  (fd : Formalism.L2.PairingIndexBounds.F.FData X D) (c : Kc) (j : ℕ) (La' : X.Lt (j + 1))

theorem GlobalTheory.FrameB.vOf_blk (v : X.Pl) (s : Fin (X.G.P.n' v)) (a a' : Fin (NN X.G.P.m X.t j)) (b b' : Fin (NN X.G.P.m X.t (j + 1))) :
    VOf Kc fd c j La' ⟨v, (s, a, b)⟩ ⟨v, (s, a', b')⟩ = if a = a' then uV Kc fd c j La' v s b b' else 0 := by sorry
