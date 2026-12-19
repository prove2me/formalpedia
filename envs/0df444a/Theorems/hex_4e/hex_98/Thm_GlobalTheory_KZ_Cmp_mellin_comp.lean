-- Prove2me | Theorems.hex_4e.hex_98.Thm_GlobalTheory_KZ_Cmp_mellin_comp
-- name    : GlobalTheory.KZ.Cmp.mellin_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T17:37:46.002155+00:00
-- url     : https://prove2.me/theorems/4e984744-75f2-5c85-8a23-366ebe13a2a1
-- title:
--   Cmp: mellin comp
-- statement:
--   The Cmp construction uses the mellin comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonvanishingTransferCharacterSumsPowerSeries.lean#L199-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonvanishingTransferCharacterSumsPowerSeries.lean#L199-L279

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
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.KZ.Cmp.mellin_comp (l : ℕ) [Fact l.Prime] (c : Coef l) (F : PowerSeries (Qbar l)) (φ : DirichletCharacter (Qbar l) l)
    (e d : ℕ) (hl2 : l ≠ 2) (hc : ∀ y : Qbar l, y ^ (l - 1) = 1 → y ∈ c.O) (hF : ∀ n, F.coeff n ∈ c.O) :
    ∃ A : PowerSeries (Qbar l), (∀ n, A.coeff n ∈ c.O) ∧
      (∀ r, 1 ≤ r → ∀ ξ : Qbar l, IsPrimitiveRoot ξ (l ^ r) →
        Cg (2 * r) ((d : Qbar l) ^ e * φ (d : ZMod l) * rSum φ e F r ξ) ((l : Qbar l) ^ r * tval A r ((1 + (l : Qbar l)) ^ e))) ∧
      ∀ k, 1 ≤ k → ∀ z : Qbar l, IsPrimitiveRoot z (l ^ (k + 1)) → ∀ ψ : DirichletCharacter (Qbar l) (l ^ (k + 1)),
        ψ.IsPrimitive → InComp φ e ψ → ∀ ζ : Qbar l, ψ⁻¹ (1 + (l : ZMod (l ^ (k + 1)))) = ζ → ζ ^ (l ^ k) = 1 →
        Cg (k + 1) (ψ⁻¹ (d : ZMod (l ^ (k + 1))) * chSum F (k + 1) z ψ) (gSum (k + 1) z ψ * tval A (l ^ (3 * k)) ζ) := by sorry
