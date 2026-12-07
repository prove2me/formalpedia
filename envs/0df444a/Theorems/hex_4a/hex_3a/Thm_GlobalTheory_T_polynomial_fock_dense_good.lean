-- Prove2me | Theorems.hex_4a.hex_3a.Thm_GlobalTheory_T_polynomial_fock_dense_good
-- name    : GlobalTheory.T.polynomial_fock_dense_good
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:22:15.817918+00:00
-- url     : https://prove2.me/theorems/4a3a98fd-3efe-5eaf-834f-5c8136304a92
-- title:
--   T: polynomial fock dense good
-- statement:
--   The T construction uses the polynomial fock dense good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialFockDenseGoodStatement.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialFockDenseGoodStatement.lean#L11-L14

import Mathlib
import Definitions.hex_fc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockDenseGood
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_54.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockDenseGoodStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polynomial_fock_dense_good : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ)
    (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (r s r' s' : ℕ), B.IsGood σ → X.IsHerm σ B r s → W.IsSkew σ B r' s' →
    Dense ((M.Pol B.ψ B.emb : Submodule ℂ (SInf F (Fin n × Fin d))) : Set (SInf F (Fin n × Fin d))) := by sorry
