-- Prove2me | Theorems.hex_85.hex_6f.Thm_GlobalTheory_AlgWtF_awfUniv_map
-- name    : GlobalTheory.AlgWtF.awfUniv_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:13:56.178985+00:00
-- url     : https://prove2.me/theorems/856f8d7a-9122-5211-a73b-1badf59ca7bf
-- title:
--   Alg Wt F: awf Univ map
-- statement:
--   The Alg Wt F construction uses the awf Univ map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAlgWeightFWeightTensorDualRepOfEmbeddings.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAlgWeightFWeightTensorDualRepOfEmbeddings.lean#L65-L75

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_da.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgWeightFWeightTensorDualRepOfEmbeddings
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AlgWtF
open Formalism.L2.DIV
open scoped Matrix
variable {ι : Type} [Fintype ι] {n : ℕ} {K : Type} [Field K]

theorem GlobalTheory.AlgWtF.awfUniv_map (M : ι → Matrix (Fin n) (Fin n) K) (F : Pol K ι n) :
    MvPolynomial.map (MvPolynomial.eval fun y : ι × Fin n × Fin n => M y.1 y.2.1 y.2.2) (awfUniv F) =
      Formalism.GradedWeylDivisibility.blockAct K (fun τ => (M τ)ᵀ) F := by sorry
