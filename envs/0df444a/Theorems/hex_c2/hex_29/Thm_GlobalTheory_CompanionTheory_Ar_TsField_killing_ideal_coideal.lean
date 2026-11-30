-- Prove2me | Theorems.hex_c2.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_TsField_killing_ideal_coideal
-- name    : GlobalTheory.CompanionTheory.Ar.TsField.killing_ideal_coideal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:46:19.746972+00:00
-- url     : https://prove2.me/theorems/c22998d0-f26d-52f9-96a1-762498ab6453
-- title:
--   Ts Field: killing ideal coideal
-- statement:
--   The Ts Field construction uses the killing ideal coideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusKernelPrimeQuotient.lean#L131-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusKernelPrimeQuotient.lean#L131-L192

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_aa.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompactCentralizerTranslate
import Definitions.hex_82.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSurjectiveZmodOfNeZero
import Definitions.hex_8d.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusKernelPrimeQuotient
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TsField
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X]
  {k : Type} [Field k]
open TensorProduct

theorem GlobalTheory.CompanionTheory.Ar.TsField.killing_ideal_coideal (b : Sp k ⟶ S) (u : splitTorus S X ⟶ G) [IsMonHom u]
    (J : Ideal (AddMonoidAlgebra k X))
    (hJ : ∀ (A : Type) [CommRing A] (ρ : AddMonoidAlgebra k X →+* A)
      (a : Sp A ⟶ S), a = spMap (ρ.comp (algebraMap k (AddMonoidAlgebra k X))) ≫ b →
      ∀ t : Over.mk a ⟶ splitTorus S X, (∀ χ, charVal t χ = ρ (AddMonoidAlgebra.single χ 1)) →
        (t ≫ u = 1 ↔ J ≤ RingHom.ker ρ)) :
    (∀ f ∈ J, Coalgebra.counit (R := k) f = 0) ∧
    (∀ f ∈ J, TensorProduct.map (J.restrictScalars k).mkQ (J.restrictScalars k).mkQ
      (Coalgebra.comul (R := k) f) = 0) := by sorry
