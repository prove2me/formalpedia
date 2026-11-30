-- Prove2me | Theorems.hex_a3.hex_b1.Thm_GlobalTheory_CutDet_exists_conj
-- name    : GlobalTheory.CutDet.exists_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:03:20.179861+00:00
-- url     : https://prove2.me/theorems/a3b12190-317e-5d7a-9989-61e4d957ee27
-- title:
--   Cut Det: exists conj
-- statement:
--   The Cut Det construction uses the exists conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L167-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L167-L188

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemCoeffSub
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLenStatement
import Definitions.hex_f7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutValueMemHeckeValueIdealOffSupportStatement
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmer
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
noncomputable section
open GlobalTheory GlobalTheory.CutDet
open scoped Kronecker
variable {O : Type} [CommRing O] [IsDomain O]

theorem GlobalTheory.CutDet.exists_conj {K ι ρ τ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [Fintype τ] [DecidableEq τ] (e : (ι → K) ≃ₗ[K] ((ρ → K) × (τ → K))) :
    ∃ (P : Matrix (ρ ⊕ τ) ι K) (Q : Matrix ι (ρ ⊕ τ) K), P * Q = 1 ∧ Q * P = 1 ∧
      ∀ (a : Matrix ι ι K) (b : Matrix ρ ρ K) (c : τ → K),
        (∀ u, e (a.mulVec u) = (b.mulVec (e u).1, fun j => c j * (e u).2 j)) →
        P * a * Q = Matrix.fromBlocks b 0 0 (Matrix.diagonal c) := by sorry
