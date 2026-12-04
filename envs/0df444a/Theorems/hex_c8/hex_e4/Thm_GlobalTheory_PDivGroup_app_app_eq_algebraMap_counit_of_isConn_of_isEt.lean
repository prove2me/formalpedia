-- Prove2me | Theorems.hex_c8.hex_e4.Thm_GlobalTheory_PDivGroup_app_app_eq_algebraMap_counit_of_isConn_of_isEt
-- name    : GlobalTheory.PDivGroup.app_app_eq_algebraMap_counit_of_isConn_of_isEt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:24.249624+00:00
-- url     : https://prove2.me/theorems/c8e40a93-16b4-5da0-8386-fe5d2cbcdc42
-- title:
--   PDiv Group: app app eq algebra Map counit of is Conn of is Et
-- statement:
--   The PDiv Group construction uses the app app eq algebra Map counit of is Conn of is Et property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearHomEtaleFactorThroughPart.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearHomEtaleFactorThroughPart.lean#L13-L40

import Mathlib
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearHomEtaleFactorThroughPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open TensorProduct Coalgebra Bialgebra WithConv
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.app_app_eq_algebraMap_counit_of_isConn_of_isEt {p : ℕ} [Fact p.Prime] {k k' : Type}
    [Field k] [CharP k p] [PerfectRing k p] [Field k'] {σ : k →+* k'} {G' G'₀ : PDivGroup p k'}
    {C : PDivGroup p k} (i₀ : G'₀ ⟶ G') (hG : G'₀.IsConn) (hC : C.IsEt) (x : SemiHom σ G' C)
    (n : ℕ) (a : C.A n) :
    i₀.app n (x.app n a) = algebraMap k' (G'₀.A n) (σ (counit (R := k) a)) := by sorry
