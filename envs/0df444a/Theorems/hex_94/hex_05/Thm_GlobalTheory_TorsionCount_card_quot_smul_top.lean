-- Prove2me | Theorems.hex_94.hex_05.Thm_GlobalTheory_TorsionCount_card_quot_smul_top
-- name    : GlobalTheory.TorsionCount.card_quot_smul_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:34.098871+00:00
-- url     : https://prove2.me/theorems/9405046c-c89b-4ddf-8814-aef01ff6a328
-- title:
--   Torsion Count: card quot smul top
-- statement:
--   The Torsion Count construction uses the card quot smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCardTorsionQuotSmulTopLePowFinrank.lean#L90-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCardTorsionQuotSmulTopLePowFinrank.lean#L90-L105

import Mathlib
import Definitions.hex_04.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCardTorsionQuotSmulTopLePowFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.TorsionCount
variable {R : Type} [CommRing R] [IsDedekindDomain R]
variable {M : Type} [AddCommGroup M] [Module R M]

theorem GlobalTheory.TorsionCount.card_quot_smul_top [Module.Finite R M] [Module.Projective R M] (I : Ideal R) [I.IsMaximal]
    [Finite (R ⧸ I)] : Finite (M ⧸ I • (⊤ : Submodule R M)) ∧
      Nat.card (M ⧸ I • (⊤ : Submodule R M)) = Nat.card (R ⧸ I) ^ Module.finrank R M := by sorry
