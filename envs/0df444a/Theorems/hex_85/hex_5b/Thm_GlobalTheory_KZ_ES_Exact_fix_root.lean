-- Prove2me | Theorems.hex_85.hex_5b.Thm_GlobalTheory_KZ_ES_Exact_fix_root
-- name    : GlobalTheory.KZ.ES.Exact.fix_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:21:56.465071+00:00
-- url     : https://prove2.me/theorems/855b15bd-c730-5e34-893f-9bd19e4309f2
-- title:
--   Exact: fix root
-- statement:
--   The Exact construction uses the fix root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsPowOfGaussValuationCongrOneAlmostAllPrimes.lean#L48-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsPowOfGaussValuationCongrOneAlmostAllPrimes.lean#L48-L99

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_f7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringGaloisStableOfKummerStatement
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroupStatement
import Definitions.hex_43.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationUniqueOnLthRootLevelFieldsStatement
import Definitions.hex_65.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularUnitsOfRootMemKummerAdjoinStatement
import Definitions.hex_51.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPowOfGaussValuationCongrOneAlmostAllPrimes
import Theorems.hex_d0.hex_e4.Thm_GlobalTheory_KZ_UnRoot_fix_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.Exact

theorem GlobalTheory.KZ.ES.Exact.fix_root {F L : Type} [Field F] [Field L] [Algebra F L] (W : ValuationSubring L) (τ : L ≃ₐ[F] L)
    (hst : ∀ x, τ x ∈ W ↔ x ∈ W) {m : ℕ} (hm : 0 < m) {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    (hv : ¬ W.valuation (m : L) < 1) {y : L} (hy : W.valuation (y ^ m - 1) < 1) (hτ : τ (y ^ m) = y ^ m) :
    τ y = y := by sorry
