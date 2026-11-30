-- Prove2me | Theorems.hex_4f.hex_2d.Thm_GlobalTheory_SqrtUnif_fractionRing_frobenius_pow
-- name    : GlobalTheory.SqrtUnif.fractionRing_frobenius_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:41:34.460028+00:00
-- url     : https://prove2.me/theorems/4f2df71e-e863-477e-b836-8962b8b6f09d
-- title:
--   Sqrt Unif: fraction Ring frobenius pow
-- statement:
--   The Sqrt Unif construction uses the fraction Ring frobenius pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FractionRingFrobeniusAlgebraMap.lean#L30-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FractionRingFrobeniusAlgebraMap.lean#L30-L53

import Mathlib
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionRingFrobeniusAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing QuadraticAlgebra
open GlobalTheory GlobalTheory.SqrtUnif
variable (p : ℕ) [hp : Fact p.Prime]

theorem GlobalTheory.SqrtUnif.fractionRing_frobenius_pow {n : ℕ} (hn : n ≠ 0) :
    WittVector.FractionRing.frobenius p (GaloisField p n) ^ n = 1 := by sorry
