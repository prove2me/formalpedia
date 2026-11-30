-- Prove2me | Theorems.hex_9e.hex_bf.Thm_GlobalTheory_TwistDet_aeval_one_sub_one
-- name    : GlobalTheory.TwistDet.aeval_one_sub_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:09:37.344341+00:00
-- url     : https://prove2.me/theorems/9ebf89c5-32c2-5d40-9c21-8c708b7330c0
-- title:
--   Twist Det: aeval one sub one
-- statement:
--   The Twist Det construction uses the aeval one sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalOneSubOne.lean#L274-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalOneSubOne.lean#L274-L276

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {i : X.Tw} {j : ℕ} {b : Bool} {n : ℕ}
variable {A : Module.End (X.O i) (Y.Fm i j b)} {bs : Fin n → Y.Fm i j b} {e : Fin n → Y.Dat i j b} {x : X.O i}

theorem GlobalTheory.TwistDet.aeval_one_sub_one {O S ι : Type} [CommRing O] [CommRing S] [Algebra O S] (p : MvPolynomial ι O) :
    MvPolynomial.aeval (fun q => (((1 : ι → Sˣ) q : Sˣ) : S) - 1) p = algebraMap O S (p.coeff 0) := by sorry
