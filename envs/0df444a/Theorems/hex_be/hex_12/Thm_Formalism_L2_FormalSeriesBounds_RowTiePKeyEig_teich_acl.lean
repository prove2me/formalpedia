-- Prove2me | Theorems.hex_be.hex_12.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_teich_acl
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.teich_acl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:59:40.14023+00:00
-- url     : https://prove2.me/theorems/be1204fb-a9d6-58f1-92a7-afce297f33ae
-- title:
--   Row Tie PKey Eig: teich acl
-- statement:
--   The Row Tie PKey Eig construction uses the teich acl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigC.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigC.lean#L16-L22

import Definitions.hex_5f.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigB
import Definitions.hex_d8.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey RowTiePProj GmExArith
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {n d : ℕ} (K : KeyData C V O n d)

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.teich_acl (hT : TeichSt)
    (hc : ∀ s : ℕ → C, (∀ n : ℕ, V.Ge n (s (n + 1) - s n)) → ∃ x, ∀ n : ℕ, V.Ge n (x - s n)) (hd : d ≠ 0)
    {B : Matrix (Fin n) (Fin n) C} (hB : B ∈ Acl K) :
    ∃ τ ∈ Acl K, τ ^ V.l ^ d = τ ∧ ((V.l : C)⁻¹) • (B - τ) ∈ Acl K := by sorry
