-- Prove2me | Theorems.hex_91.hex_40.Thm_GlobalTheory_T_ramificationIdx_dvd_of_galois_degree_dvd_unit_dvr
-- name    : GlobalTheory.T.ramificationIdx_dvd_of_galois_degree_dvd_unit_dvr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:33:21.89179+00:00
-- url     : https://prove2.me/theorems/9140481a-e59f-43f2-9603-2000b7361665
-- title:
--   T: ramification Idx dvd of galois degree dvd unit dvr
-- statement:
--   The T construction uses the ramification Idx dvd of galois degree dvd unit dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationIdxDvdOfGaloisDegreeDvdUnitDvrStatement.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamificationIdxDvdOfGaloisDegreeDvdUnitDvrStatement.lean#L7-L14

import Mathlib
import Definitions.hex_99.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationIdxDvdOfGaloisDegreeDvdUnitDvr
import Mathlib
import Definitions.hex_dc.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationIdxDvdOfGaloisDegreeDvdUnitDvrStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ramificationIdx_dvd_of_galois_degree_dvd_unit_dvr : ∀ (S K L : Type) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Field K] [Algebra S K]
    [IsFractionRing S K] [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    [FiniteDimensional K L] [IsGalois K L] (q : ℕ), 0 < q → IsUnit (q : S) →
    Module.finrank K L ∣ q →
    (∀ P : Ideal (integralClosure S L), P.IsMaximal → P.ramificationIdx S ∣ q) ∧
    (∀ P : Ideal (integralClosure S L), P.IsMaximal → ∀ [P.LiesOver (maximalIdeal S)],
      Algebra.IsSeparable (S ⧸ maximalIdeal S) (integralClosure S L ⧸ P)) := by sorry
