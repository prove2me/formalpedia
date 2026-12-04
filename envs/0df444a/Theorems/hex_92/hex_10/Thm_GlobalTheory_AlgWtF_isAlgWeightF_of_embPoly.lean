-- Prove2me | Theorems.hex_92.hex_10.Thm_GlobalTheory_AlgWtF_isAlgWeightF_of_embPoly
-- name    : GlobalTheory.AlgWtF.isAlgWeightF_of_embPoly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:11:37.509113+00:00
-- url     : https://prove2.me/theorems/92104e3e-fcb6-5308-8b1e-6925eddb6653
-- title:
--   Alg Wt F: is Alg Weight F of emb Poly
-- statement:
--   The Alg Wt F construction uses the is Alg Weight F of emb Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAlgWeightFWeightTensorDualRepOfEmbeddings.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAlgWeightFWeightTensorDualRepOfEmbeddings.lean#L38-L54

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_da.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAlgWeightFWeightTensorDualRepOfEmbeddings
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
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {K : Type} [Field K]

theorem GlobalTheory.AlgWtF.isAlgWeightF_of_embPoly {W : Type} [AddCommGroup W] [Module K W] (ρ : Representation K (GQ L n) W)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K W)
    (Q : ι → ι → MvPolynomial ((L →+* K) × Fin n × Fin n) K)
    (hQ : ∀ γ : GQ L n, LinearMap.toMatrix b b (ρ γ) =
      fun i j => MvPolynomial.eval (awfPt ((ratHom γ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)) (Q i j)) :
    NX.IsAlgWeightF L n K ρ := by sorry
