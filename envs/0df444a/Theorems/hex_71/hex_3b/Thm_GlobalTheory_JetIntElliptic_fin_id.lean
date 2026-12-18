-- Prove2me | Theorems.hex_71.hex_3b.Thm_GlobalTheory_JetIntElliptic_fin_id
-- name    : GlobalTheory.JetIntElliptic.fin_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:18:57.111363+00:00
-- url     : https://prove2.me/theorems/713bc906-9bc3-5bcd-ab6b-050ff39d6e57
-- title:
--   Jet Int Elliptic: fin id
-- statement:
--   The Jet Int Elliptic construction uses the fin id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CMLatticeDividedPowerJetIntegralityOfHyp.lean#L131-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CMLatticeDividedPowerJetIntegralityOfHyp.lean#L131-L140

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_eb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityRamifiedOfExpansion
import Definitions.hex_63.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeWeightTwoContinuationOfFunctionalEquationStatement
import Definitions.hex_87.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LipschitzFormulaTotallyRealPoissonStatement
import Definitions.hex_c9.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinExpansionOfLipschitzHeckeZetaStatement
import Definitions.hex_d7.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeformedLatticeSumDerivativesEqEisensteinJets
import Definitions.hex_93.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivCmTypeRealEmbeddingsStatement
import Definitions.hex_bc.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestLast
import Definitions.hex_29.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPassScaled
import Definitions.hex_60.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeTwoMulPadicValIntDiscr
import Definitions.hex_04.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicValIntDiscrDivLeDeltaVp
import Definitions.hex_c6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntOfIsIntegral
import Definitions.hex_6f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicOfRationalValuation
import Definitions.hex_e5.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SzJetConj
import Definitions.hex_2f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CMLatticeDividedPowerJetIntegralityOfHyp
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatValRam GlobalTheory.HilbFam GlobalTheory.QFam GlobalTheory.WpFam
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsFieldData IsIntLattice c_vp cE_vp a0 delta_vp)
open ReciprocityTheory.ChartRestriction.L1 (IsTauOf DD jT)
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb)
open scoped UpperHalfPlane Classical
open GlobalTheory GlobalTheory.JetIntElliptic

theorem GlobalTheory.JetIntElliptic.fin_id (jt Ω p n lp γ pi im r : ℂ) (t f K : ℕ) (hΩ : Ω ≠ 0) (hp : p ≠ 0) (hlp : lp ≠ 0) (hpi : pi ≠ 0) (him : im ≠ 0)
    (hr : r ≠ 0) :
    n ^ (t * f) * jt * ((2 * pi / r * γ / (Ω / lp) / (Ω / lp)) ^ K / ((Ω / lp) ^ t) ^ f) =
      jt * (pi / im) ^ K / p ^ (t * f + 2 * K) / (Ω * 1 / p) ^ (t * f + 2 * K) * (n * lp) ^ (t * f) *
        (2 * im / r * γ * lp ^ 2) ^ K := by sorry
