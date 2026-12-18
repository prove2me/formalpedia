-- Prove2me | Theorems.hex_bb.hex_69.Thm_GlobalTheory_Dieu_EtFromConn_isTr_comp
-- name    : GlobalTheory.Dieu.EtFromConn.isTr_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:37:05.810096+00:00
-- url     : https://prove2.me/theorems/bb69d36a-46dc-52b6-ab56-47dab52c0013
-- title:
--   Et From Conn: is Tr comp
-- statement:
--   The Et From Conn construction uses the is Tr comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleDieudonneTransposeComp.lean#L34-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleDieudonneTransposeComp.lean#L34-L168

import Mathlib
import Definitions.hex_6e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRedDual
import Definitions.hex_c6.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupBaseChangeIsConnIsEtPerfect
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneBaseChangeBasisStatement
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_6f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleDieudonneTransposeComp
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

theorem GlobalTheory.Dieu.EtFromConn.isTr_comp : ∀ (p : ℕ) [Fact p.Prime] (B : Base p (fun _ _ G => G.IsConn)) (k k' k'' : Type) [Field k] [CharP k p] [PerfectRing k p] [Field k'] [CharP k' p] [PerfectRing k' p] [Field k''] [CharP k'' p] [PerfectRing k'' p] (σ : k →+* k') (τ : k' →+* k'') (υ : k →+* k'') (G'' : PDivGroup p k'') (G' : PDivGroup p k') (G : PDivGroup p k) (h'' : G''.IsEt) (h' : G'.IsEt) (h : G.IsEt) (s : SemiHom σ G' G) (t : SemiHom τ G'' G') (u : SemiHom υ G'' G), (∀ n a, u.app n a = t.app n (s.app n a)) → ∀ (l : Mod B G h) (l' : Mod B G' h') (l'' : Mod B G'' h''), IsTr B σ h' h s l l' → IsTr B τ h'' h' t l' l'' → IsTr B υ h'' h u l l'' := by sorry
