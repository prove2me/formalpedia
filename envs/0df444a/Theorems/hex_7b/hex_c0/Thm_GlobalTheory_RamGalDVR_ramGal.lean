-- Prove2me | Theorems.hex_7b.hex_c0.Thm_GlobalTheory_RamGalDVR_ramGal
-- name    : GlobalTheory.RamGalDVR.ramGal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:09:08.718954+00:00
-- url     : https://prove2.me/theorems/7bc0a8ec-cf77-464a-8151-a1afa92a4f90
-- title:
--   Ram Gal DVR: ram Gal
-- statement:
--   The Ram Gal DVR construction uses the ram Gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationIdxDvdOfGaloisDegreeDvdUnitDvr.lean#L36-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationIdxDvdOfGaloisDegreeDvdUnitDvr.lean#L36-L83

import Mathlib
import Definitions.hex_99.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationIdxDvdOfGaloisDegreeDvdUnitDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.RamGalDVR

theorem GlobalTheory.RamGalDVR.ramGal : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Field K] [Algebra S K]
    [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [IsGalois K L] (q : ℕ), 0 < q → IsUnit (q : S) →
    Module.finrank K L ∣ q →
    (∀ P : Ideal (integralClosure S L), P.IsMaximal → P.ramificationIdx S ∣ q) ∧
    (∀ P : Ideal (integralClosure S L), P.IsMaximal → ∀ [P.LiesOver (maximalIdeal S)],
      Algebra.IsSeparable (S ⧸ maximalIdeal S) (integralClosure S L ⧸ P)) := by sorry
