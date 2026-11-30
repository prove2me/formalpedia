-- Prove2me | Theorems.hex_c2.hex_28.Thm_GlobalTheory_CutDet_det_generic_eq_zero
-- name    : GlobalTheory.CutDet.det_generic_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:03:19.994124+00:00
-- url     : https://prove2.me/theorems/c228894e-2918-5ec7-9541-3eabf21db3c7
-- title:
--   Cut Det: det generic eq zero
-- statement:
--   The Cut Det construction uses the det generic eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L295-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L295-L313

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemCoeffSub
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLenStatement
import Definitions.hex_f7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutValueMemHeckeValueIdealOffSupportStatement
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmer
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
open MvPolynomial

theorem GlobalTheory.CutDet.det_generic_eq_zero (hinj : Function.Injective (algebraMap O K)) {ι G N : Type}
    [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G] [Fintype N]
    (a : N → G → G → Matrix ι ι O) (v : G → ι → K) (hv : v ≠ 0)
    (h : ∀ k p, ∑ q, ((a k p q).map (algebraMap O K)).mulVec (v q) = 0) :
    (Matrix.of fun pa qb : G × ι => ∑ k, (X k : MvPolynomial N O) * C (a k pa.1 qb.1 pa.2 qb.2)).det = 0 := by sorry
