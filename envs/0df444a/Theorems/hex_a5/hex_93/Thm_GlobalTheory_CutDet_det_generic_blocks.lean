-- Prove2me | Theorems.hex_a5.hex_93.Thm_GlobalTheory_CutDet_det_generic_blocks
-- name    : GlobalTheory.CutDet.det_generic_blocks
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:03:14.521247+00:00
-- url     : https://prove2.me/theorems/a5934932-e357-5eeb-8fd1-126e0ec36eae
-- title:
--   Cut Det: det generic blocks
-- statement:
--   The Cut Det construction uses the det generic blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L254-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L254-L291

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

theorem GlobalTheory.CutDet.det_generic_blocks (hinj : Function.Injective (algebraMap O K)) {ι ρ τ G N : Type}
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype τ] [DecidableEq τ]
    [Fintype G] [DecidableEq G] [Fintype N]
    (P : Matrix (ρ ⊕ τ) ι K) (Q : Matrix ι (ρ ⊕ τ) K) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (a : N → G → G → Matrix ι ι O) (b : N → G → G → Matrix ρ ρ O) (c : τ → N → G → G → O)
    (h : ∀ k p q, P * (a k p q).map (algebraMap O K) * Q =
      Matrix.fromBlocks ((b k p q).map (algebraMap O K)) 0 0
        (Matrix.diagonal fun j => algebraMap O K (c j k p q))) :
    (Matrix.of fun pa qb : G × ι => ∑ k, (X k : MvPolynomial N O) * C (a k pa.1 qb.1 pa.2 qb.2)).det =
      (Matrix.of fun pa qb : G × ρ => ∑ k, (X k : MvPolynomial N O) * C (b k pa.1 qb.1 pa.2 qb.2)).det *
        ∏ j, (Matrix.of fun p q : G => ∑ k, (X k : MvPolynomial N O) * C (c j k p q)).det := by sorry
