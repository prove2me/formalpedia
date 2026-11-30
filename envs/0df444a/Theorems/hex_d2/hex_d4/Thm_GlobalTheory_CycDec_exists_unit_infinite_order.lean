-- Prove2me | Theorems.hex_d2.hex_d4.Thm_GlobalTheory_CycDec_exists_unit_infinite_order
-- name    : GlobalTheory.CycDec.exists_unit_infinite_order
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:08:02.089734+00:00
-- url     : https://prove2.me/theorems/d2d4f4de-c176-40f3-b51e-a0d2c371ae1e
-- title:
--   Cyc Dec: exists unit infinite order
-- statement:
--   The Cyc Dec construction uses the exists unit infinite order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDecompositionGroupCyclotomicCharacterZpowN.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDecompositionGroupCyclotomicCharacterZpowN.lean#L9-L30

import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_00.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionGroupCyclotomicCharacterZpowN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory GlobalTheory.CycDec

theorem GlobalTheory.CycDec.exists_unit_infinite_order (l : ℕ) [Fact l.Prime] :
    ∃ u : ℤ_[l]ˣ, ∀ n : ℤ, n ≠ 0 → u ^ n ≠ 1 := by sorry
