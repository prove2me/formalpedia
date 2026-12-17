-- Prove2me | Theorems.hex_c6.hex_05.Thm_GlobalTheory_FockInclCyc_exists_cyclic_pair
-- name    : GlobalTheory.FockInclCyc.exists_cyclic_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:34:33.294976+00:00
-- url     : https://prove2.me/theorems/c60505b2-f292-564c-b132-fb157e3b423f
-- title:
--   Fock Incl Cyc: exists cyclic pair
-- statement:
--   The Fock Incl Cyc construction uses the exists cyclic pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairDescentCaseB.lean#L41-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairDescentCaseB.lean#L41-L115

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_7a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensInclInjective
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBLocalZetaIdentityStatement
import Definitions.hex_52.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedHarmonicPolynomialDecompositionStatement
import Definitions.hex_ce.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedHarmonicPolynomialIntegral
import Definitions.hex_2b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedHarmonicPolynomialVanishingStatement
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBArchimedeanIntegralStatement
import Definitions.hex_7a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBGlobalIntegral
import Definitions.hex_2f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPolynomialsInclusionLeStatement
import Definitions.hex_73.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairDescentCaseB
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl
open GlobalTheory GlobalTheory.FockInclCyc

theorem GlobalTheory.FockInclCyc.exists_cyclic_pair : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a (b + 2)) (Rf : FinMaps F a (b + 2))
      (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W) (R₁ : RealMaps F a b) (Rf₁ : FinMaps F a b),
      IsMatched B G X om om' R Rf → IsMatched B G₁ X om₁ om₁' R₁ Rf₁ →
      ∃ g₀ ∈ fockDeg G₁.M B.ψ B.emb (lowDegInf B G₁.M R₁.p), ∃ f₀ ∈ G.M.Pol B.ψ B.emb,
        R.p f₀ ∈ twPart B G.M om R.p G₁.W H' X.β ((a : ℝ) / 2) (lowPartInf B G.M R.p) ∧ R.p f₀ ≠ 0 ∧
        ∀ (ι : Type) (s : Finset ι) (c : ι → ℂ) (k : ι → UA σ G.W.J) (k₁ : ι → UA σ G₁.W.J)
          (g : ι → SInf F (Fin a × Fin (a + b))) (f : ι → SInf F (Fin a × Fin (a + (b + 2)))),
          (∀ i ∈ s, k i ∈ KInf σ G.W B.emb ∧ k₁ i ∈ KInf σ G₁.W B.emb ∧ IsLevi H' 1 (k₁ i) (k i) ∧
            Acts (evI F) (om₁ (1, k₁ i)) g₀ (g i) ∧ Acts (evI F) (om (1, k i)) f₀ (f i)) →
          ∑ i ∈ s, c i • R₁.p (g i) = 0 → ∑ i ∈ s, c i • R.p (f i) = 0 := by sorry
