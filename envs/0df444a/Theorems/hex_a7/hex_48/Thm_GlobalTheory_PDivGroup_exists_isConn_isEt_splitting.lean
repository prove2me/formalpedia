-- Prove2me | Theorems.hex_a7.hex_48.Thm_GlobalTheory_PDivGroup_exists_isConn_isEt_splitting
-- name    : GlobalTheory.PDivGroup.exists_isConn_isEt_splitting
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:56:47.894545+00:00
-- url     : https://prove2.me/theorems/a748cd65-dcea-5c3a-a4cd-4304b3001167
-- title:
--   PDiv Group: exists is Conn is Et splitting
-- statement:
--   The PDiv Group construction uses the exists is Conn is Et splitting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsConnIsEtSplitting.lean#L15-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsConnIsEtSplitting.lean#L15-L44

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_b3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPerfectIdempotentStatement
import Definitions.hex_74.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIdempotentSplitFieldStatement
import Definitions.hex_bc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConnIsEtSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory
open GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.exists_isConn_isEt_splitting :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k),
      ∃ (G₀ G₁ : PDivGroup p k) (i₀ : G₀ ⟶ G) (q₀ : G ⟶ G₀) (i₁ : G₁ ⟶ G) (q₁ : G ⟶ G₁),
        G₀.IsConn ∧ G₁.IsEt ∧ i₀ ≫ q₀ = 𝟙 G₀ ∧ i₁ ≫ q₁ = 𝟙 G₁ ∧ q₀ ≫ i₀ + q₁ ≫ i₁ = 𝟙 G := by sorry
