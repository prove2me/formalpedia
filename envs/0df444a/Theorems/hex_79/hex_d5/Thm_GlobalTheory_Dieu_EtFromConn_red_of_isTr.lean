-- Prove2me | Theorems.hex_79.hex_d5.Thm_GlobalTheory_Dieu_EtFromConn_red_of_isTr
-- name    : GlobalTheory.Dieu.EtFromConn.red_of_isTr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T02:36:35.029785+00:00
-- url     : https://prove2.me/theorems/79d522c8-5c59-5afc-8f16-274f52e3341e
-- title:
--   Et From Conn: red of is Tr
-- statement:
--   The Et From Conn construction uses the red of is Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleDieudonneTransposeEqRigidifiedExtensionPull.lean#L32-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleDieudonneTransposeEqRigidifiedExtensionPull.lean#L32-L93

import Definitions.hex_6e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRedDual
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeEqRigidifiedExtensionPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.Dieu.EtFromConn
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.EtFromConn
set_option maxHeartbeats 2000000

theorem GlobalTheory.Dieu.EtFromConn.red_of_isTr (p : ℕ) [Fact p.Prime] (B : Base p (fun _ _ G => G.IsConn)) (k k' : Type)
    [Field k] [CharP k p] [PerfectRing k p] [Field k'] [CharP k' p] [PerfectRing k' p]
    (σ : k →+* k') (G' : PDivGroup p k') (G : PDivGroup p k) (h' : G'.IsEt) (h : G.IsEt)
    (s : SemiHom σ G' G) (l : Mod B G h) (l' : Mod B G' h') (hT : IsTr B σ h' h s l l') :
    red B G' h' l' = s.rig (red B G h l) := by sorry
