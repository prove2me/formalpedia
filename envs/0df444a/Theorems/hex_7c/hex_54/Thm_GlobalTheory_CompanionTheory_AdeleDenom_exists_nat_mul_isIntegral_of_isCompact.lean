-- Prove2me | Theorems.hex_7c.hex_54.Thm_GlobalTheory_CompanionTheory_AdeleDenom_exists_nat_mul_isIntegral_of_isCompact
-- name    : GlobalTheory.CompanionTheory.AdeleDenom.exists_nat_mul_isIntegral_of_isCompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:26:30.996063+00:00
-- url     : https://prove2.me/theorems/7c5484bc-7b26-542e-babf-fee3ea7cc6f6
-- title:
--   Adele Denom: exists nat mul is Integral of is Compact
-- statement:
--   The Adele Denom construction uses the exists nat mul is Integral of is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactFiniteAdelicDenominator.lean#L29-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactFiniteAdelicDenominator.lean#L29-L80

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_e9.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFrameIdem
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_5d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNsmulPaddedLatticeMemBasisProduct
import Definitions.hex_98.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFiniteAdelicDenominator
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdeleDenom
open IsDedekindDomain

theorem GlobalTheory.CompanionTheory.AdeleDenom.exists_nat_mul_isIntegral_of_isCompact (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (L : Set (Af F ⊗[F] E)) (hL : IsCompact L) :
    ∃ d : ℕ, 0 < d ∧ ∀ e : E, inclR (F := F) (Af F) e ∈ L → IsIntegral ℤ ((d : E) * e) := by sorry
