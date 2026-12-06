-- Prove2me | Theorems.hex_9b.hex_0e.Thm_GlobalTheory_CompanionTheory_UnitaryCorrection_exists_diag_unit
-- name    : GlobalTheory.CompanionTheory.UnitaryCorrection.exists_diag_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:15:18.974615+00:00
-- url     : https://prove2.me/theorems/9b0ee1fc-d99e-5a08-b181-166801f88fb8
-- title:
--   Unitary Correction: exists diag unit
-- statement:
--   The Unitary Correction construction uses the exists diag unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDiagUnit.lean#L106-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDiagUnit.lean#L106-L183

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_8f.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDiagUnit
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitaryCorrection
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.CompanionTheory.UnitaryCorrection.exists_diag_unit (σ : L →+* L) (hσσ : ∀ x, σ (σ x) = x)
    (hσv : ∀ x, Valued.v (σ x) = Valued.v x)
    (hyp : ∀ c : L, σ c = c → Valued.v c = 1 → ∃ s : L, Valued.v s = 1 ∧ σ s * s = c)
    {n : ℕ} (H H' : Matrix (Fin n) (Fin n) L) (hHH : H * H' = 1)
    (hI : ∀ i j, Valued.v (H i j) ≤ 1) (hI' : ∀ i j, Valued.v (H' i j) ≤ 1)
    (hsupp : ∀ i j, H i j ≠ 0 → j = Fin.rev i)
    (hherm : ∀ i j, σ (H j i) = H i j) :
    ∃ s : Fin n → L, (∀ i, Valued.v (s i) = 1) ∧
      ∀ i, σ (s i) * H i (Fin.rev i) * s (Fin.rev i) = 1 := by sorry
