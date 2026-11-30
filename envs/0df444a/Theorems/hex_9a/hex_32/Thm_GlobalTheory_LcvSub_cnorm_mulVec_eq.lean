-- Prove2me | Theorems.hex_9a.hex_32.Thm_GlobalTheory_LcvSub_cnorm_mulVec_eq
-- name    : GlobalTheory.LcvSub.cnorm_mulVec_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:29:05.596305+00:00
-- url     : https://prove2.me/theorems/9a32a6ba-f311-5526-94a8-3a04890dd5ca
-- title:
--   Lcv Sub: cnorm mul Vec eq
-- statement:
--   The Lcv Sub construction uses the cnorm mul Vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NegRankMulLogLeLogCovolumeHermitian.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NegRankMulLogLeLogCovolumeHermitian.lean#L27-L35

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_1c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PosDefExistsFrame
import Definitions.hex_b1.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EmbGramDetConjugate
import Definitions.hex_33.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecInjectiveMapOfLinearIndependent
import Definitions.hex_cf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NegLogLeLcvOfIntegralForm
import Definitions.hex_d4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NegRankMulLogLeLogCovolumeHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.LcvSub

theorem GlobalTheory.LcvSub.cnorm_mulVec_eq {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m k ℂ) (B : Matrix n k ℂ) (h : Aᴴ * A = Bᴴ * B) (u : k → ℂ) :
    Formalism.HermitianLatticesTheory.cnorm (A *ᵥ u) = Formalism.HermitianLatticesTheory.cnorm (B *ᵥ u) := by sorry
