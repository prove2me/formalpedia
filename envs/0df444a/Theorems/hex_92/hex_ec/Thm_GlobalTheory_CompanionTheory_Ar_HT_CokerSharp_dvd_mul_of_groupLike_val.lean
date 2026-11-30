-- Prove2me | Theorems.hex_92.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_HT_CokerSharp_dvd_mul_of_groupLike_val
-- name    : GlobalTheory.CompanionTheory.Ar.HT.CokerSharp.dvd_mul_of_groupLike_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:34:07.557137+00:00
-- url     : https://prove2.me/theorems/92ecab46-ffde-50fd-a992-b5a92589bb6a
-- title:
--   Coker Sharp: dvd mul of group Like val
-- statement:
--   The Coker Sharp construction uses the dvd mul of group Like val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DvdMulOfGroupLikeVal.lean#L289-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DvdMulOfGroupLikeVal.lean#L289-L345

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
import Definitions.hex_aa.hex_66.Def_ReciprocityTheory_DualLattices_BlockOneMulMulBlockOne
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_GroupLikeDerivation_exists_isGroupLikeElem
import Theorems.hex_b8.hex_f0.Thm_GlobalTheory_GroupLikeDerivation_inlHom_mul_inrHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv GlobalTheory GlobalTheory.PDivGroup GlobalTheory.PDiv
open GlobalTheory.GroupLikeDerivation (extProd extProd_tmul inlHom inrHom mulHom extendHom inlHom_mul_inrHom
  exists_isGroupLikeElem)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.CokerSharp
variable {C : Type} [Field C] (v : Valuation C NNReal)

theorem GlobalTheory.CompanionTheory.Ar.HT.CokerSharp.dvd_mul_of_groupLike_val (p : ℕ) [Fact p.Prime] [hac : IsAlgClosed C] [h0 : CharZero C]
    (O : Type) [CommRing O] [hA : Algebra O C] (hv : v.Integers O) (hp : v (p : C) < 1)
    (B : Type) [CommRing B] [Bialgebra O B] [Coalgebra.IsCocomm O B]
    [Module.Finite O B] [Module.Projective O B] (q : O) (hq : q ≠ 0)
    (D : B →ₗ[O] O)
    (hD : ∀ a b : B, q ∣ D (a * b) - Coalgebra.counit (R := O) a * D b -
      Coalgebra.counit (R := O) b * D a)
    (hu : ∀ u : B, IsGroupLikeElem O u → q ∣ D u)
    (κ : O) (hκ : v (algebraMap O C κ) ^ (p - 1) ≤ v (p : C)) (a : B) :
    q ∣ κ * D a := by sorry
