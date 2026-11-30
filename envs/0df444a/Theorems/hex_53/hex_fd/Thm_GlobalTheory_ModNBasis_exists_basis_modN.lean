-- Prove2me | Theorems.hex_53.hex_fd.Thm_GlobalTheory_ModNBasis_exists_basis_modN
-- name    : GlobalTheory.ModNBasis.exists_basis_modN
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:47:07.640208+00:00
-- url     : https://prove2.me/theorems/53fd4517-5d3c-433d-bdc9-7b6bacd1f4f7
-- title:
--   Mod NBasis: exists basis mod N
-- statement:
--   The Mod NBasis construction uses the exists basis mod N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisModN.lean#L48-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisModN.lean#L48-L127

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisModN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.ModNBasis
variable {O : Type*} [CommRing O] [IsDedekindDomain O]

theorem GlobalTheory.ModNBasis.exists_basis_modN {M : Type*} [AddCommGroup M] [Module O M] [Module.Finite O M]
    [Module.Projective O M] {n : O} (hn0 : n ≠ 0) :
    ∃ e : Fin (Module.finrank O M) → M,
      (∀ a : M, ∃ c : Fin (Module.finrank O M) → O, ∃ w : M, a - ∑ i, c i • e i = n • w) ∧
      ∀ c : Fin (Module.finrank O M) → O, (∃ w : M, ∑ i, c i • e i = n • w) → ∀ i, n ∣ c i := by sorry
