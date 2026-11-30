-- Prove2me | Theorems.hex_c3.hex_6f.Thm_GlobalTheory_Shin_prod_rootSum_map_algEquiv
-- name    : GlobalTheory.Shin.prod_rootSum_map_algEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:01:17.800951+00:00
-- url     : https://prove2.me/theorems/c36fb8e4-3220-490f-b734-d044554a1650
-- title:
--   Shin: prod root Sum map alg Equiv
-- statement:
--   The Shin construction uses the prod root Sum map alg Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdRootPowerSumMapGaloisEq.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdRootPowerSumMapGaloisEq.lean#L9-L30

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_ea.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSumMapFrobeniusPowStatement
import Definitions.hex_53.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdRootPowerSumMapGaloisEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin

theorem GlobalTheory.Shin.prod_rootSum_map_algEquiv : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F']
    (θ : AlgebraicClosure F' →* ℂ) (k : ℕ) (P : F'[X]),
    ∏ t : F' ≃ₐ[F] F', rootSum θ k (P.map (t : F' →+* F')) =
      ∏ j ∈ Finset.range (Module.finrank F F'), rootSum θ (k * Nat.card F ^ j) P := by sorry
