-- Prove2me | Theorems.hex_6c.hex_ad.Thm_P2M_GlobalTheory_T_exists_largest_model__84ed8c9e81cb
-- name    : P2M_GlobalTheory_T_exists_largest_model__84ed8c9e81cb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:53:02.511087+00:00
-- url     : https://prove2.me/theorems/6cadf9e5-9be2-52e2-b44d-ebf063aead99
-- title:
--   P2 M Global Theory T exists largest model  84ed8c9e81cb: P2 M Global Theory T exists largest model  84ed8c9e81cb
-- statement:
--   The P2 M Global Theory T exists largest model  84ed8c9e81cb construction uses the P2 M Global Theory T exists largest model  84ed8c9e81cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLargestModelStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLargestModelStatement.lean#L8-L9

import Mathlib
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargestModel
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_23.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargestModelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_largest_model__84ed8c9e81cb : ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (F : DFun R n G) {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt) (A : Ob k G) (N₀ : Lats k n A.m), M.Model A N₀ → ∃ N, M.Model A N ∧ ∀ N', M.Model A N' → ∀ i, N' i ≤ N i := by sorry

alias «GlobalTheory».«T».«exists_largest_model'» := P2M_GlobalTheory_T_exists_largest_model__84ed8c9e81cb
