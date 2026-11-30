-- Prove2me | Theorems.hex_49.hex_2d.Thm_GlobalTheory_CutDet_det_blocks
-- name    : GlobalTheory.CutDet.det_blocks
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:03:14.800258+00:00
-- url     : https://prove2.me/theorems/492d6e6a-ef91-533a-95a1-a502dc4c082d
-- title:
--   Cut Det: det blocks
-- statement:
--   The Cut Det construction uses the det blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L144-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LengthHeckeQuotientLeCocycleSpanDeterminant.lean#L144-L165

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

theorem GlobalTheory.CutDet.det_blocks {L ι ρ τ G : Type} [CommRing L] [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [Fintype τ] [DecidableEq τ] [Fintype G] [DecidableEq G]
    (P : Matrix (ρ ⊕ τ) ι L) (Q : Matrix ι (ρ ⊕ τ) L) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (a : G → G → Matrix ι ι L) (b : G → G → Matrix ρ ρ L) (c : τ → G → G → L)
    (h : ∀ p q, P * a p q * Q = Matrix.fromBlocks (b p q) 0 0 (Matrix.diagonal fun j => c j p q)) :
    (Matrix.of fun pa qb : G × ι => a pa.1 qb.1 pa.2 qb.2).det =
      (Matrix.of fun pa qb : G × ρ => b pa.1 qb.1 pa.2 qb.2).det *
        ∏ j, (Matrix.of fun p q => c j p q).det := by sorry
