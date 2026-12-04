-- Prove2me | Theorems.hex_c5.hex_ac.Thm_GlobalTheory_CMModel_modelAt_of_stable_torsion
-- name    : GlobalTheory.CMModel.modelAt_of_stable_torsion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:40:58.477484+00:00
-- url     : https://prove2.me/theorems/c5acac68-5677-546a-89cb-fb229f570818
-- title:
--   CMModel: model At of stable torsion
-- statement:
--   The CMModel construction uses the model At of stable torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralModelOfGaloisStableTorsion.lean#L15-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralModelOfGaloisStableTorsion.lean#L15-L44

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_3c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassCoeffsIntegralAverageChangeOfVariableStatement
import Definitions.hex_fc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntVVariableChangeStatement
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralJOfNonrealMultiplierStatement
import Definitions.hex_1b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisStableLatticePointsSymmetricMemStatement
import Definitions.hex_33.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCoordsMemOfOddStatement
import Definitions.hex_f8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDerivWeierstrassPOddTorsionStatement
import Definitions.hex_2f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralModelOfGaloisStableTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology

theorem GlobalTheory.CMModel.modelAt_of_stable_torsion : ∀ (L : PeriodPair) (β u : ℂ) (V : ValuationSubring ℂ) (N : ℕ), MulStable L β → β.im ≠ 0 → V.valuation u ^ 12 = V.valuation (latticeCurve L).Δ → V.valuation (N : ℂ) = 1 → Odd N → ∀ (F : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (T : ι → ℂ), L.g₂ ∈ F → L.g₃ ∈ F → u ∈ F → Stable L F T → (∀ i, T i ∉ L.lattice ∧ (N : ℂ) * T i ∈ L.lattice) → V.valuation (Fintype.card ι : ℂ) = 1 → ModelAt V F (latticeCurve L) 1 := by sorry
