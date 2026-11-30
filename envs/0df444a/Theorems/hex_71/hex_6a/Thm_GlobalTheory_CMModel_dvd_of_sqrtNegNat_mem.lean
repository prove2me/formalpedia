-- Prove2me | Theorems.hex_71.hex_6a.Thm_GlobalTheory_CMModel_dvd_of_sqrtNegNat_mem
-- name    : GlobalTheory.CMModel.dvd_of_sqrtNegNat_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:06:27.601852+00:00
-- url     : https://prove2.me/theorems/716abb8c-8ae4-5689-b116-b57efbc8f44e
-- title:
--   CMModel: dvd of sqrt Neg Nat mem
-- statement:
--   The CMModel construction uses the dvd of sqrt Neg Nat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegersLatticeInvariantsNeZero.lean#L36-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegersLatticeInvariantsNeZero.lean#L36-L54

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_8c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegersLatticeInvariantsNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Published Formalism.L2.Th1.F
open scoped IntermediateField
open GlobalTheory GlobalTheory.CMModel

theorem GlobalTheory.CMModel.dvd_of_sqrtNegNat_mem {p q : ℕ} (hp : p.Prime) (h : sqrtNegNat q ∈ ℚ⟮sqrtNegNat p⟯) :
    p ∣ q := by sorry
