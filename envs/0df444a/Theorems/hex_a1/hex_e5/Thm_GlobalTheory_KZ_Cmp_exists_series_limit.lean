-- Prove2me | Theorems.hex_a1.hex_e5.Thm_GlobalTheory_KZ_Cmp_exists_series_limit
-- name    : GlobalTheory.KZ.Cmp.exists_series_limit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T17:38:38.555502+00:00
-- url     : https://prove2.me/theorems/a1e5c456-e717-5aab-83f2-3e08b27418f9
-- title:
--   Cmp: exists series limit
-- statement:
--   The Cmp construction uses the exists series limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonvanishingTransferCharacterSumsPowerSeries.lean#L21-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonvanishingTransferCharacterSumsPowerSeries.lean#L21-L56

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_45.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRootsStatement
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_78.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TruncatedShiftedSeriesEqIntegralPolyCombinationStatement
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterTwistedSumCongrGaussSumDiracStatement
import Definitions.hex_f2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AmiceRiemannSumCongrDiracCoefficientsStatement
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerDecompositionDirichletTwistedPowerStatement
import Definitions.hex_86.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveCharacterTwistStatement
import Definitions.hex_1b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormGaussSumModPrimePowerLeHalfPowerStatement
import Definitions.hex_3a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussSumModPrimePowerMulInvEqPrimePowStatement
import Definitions.hex_b2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonvanishingTransferCharacterSumsPowerSeries
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.Cmp

theorem GlobalTheory.KZ.Cmp.exists_series_limit : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (b : ℕ → ℕ → Qbar l) (t : ℕ → ℕ → ℕ), (∀ N j, b N j ∈ c.O) → ∃ A : PowerSeries (Qbar l), (∀ n, A.coeff n ∈ c.O) ∧ ∀ (g z X : Qbar l) (M N₀ : ℕ) (δ : ℝ), ‖z - 1‖ ≤ 1 → ‖g‖ * ‖z - 1‖ ^ M ≤ δ → (∀ N, N₀ ≤ N → ‖g * ∑ j ∈ Finset.range N, b N j * z ^ (t N j) - X‖ ≤ δ) → ‖g * tval A M z - X‖ ≤ δ := by sorry
