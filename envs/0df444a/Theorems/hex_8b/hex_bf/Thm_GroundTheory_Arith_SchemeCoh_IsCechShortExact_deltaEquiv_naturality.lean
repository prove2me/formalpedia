-- Prove2me | Theorems.hex_8b.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_IsCechShortExact_deltaEquiv_naturality
-- name    : GroundTheory.Arith.SchemeCoh.IsCechShortExact.deltaEquiv_naturality
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:43:31.745142+00:00
-- url     : https://prove2.me/theorems/8bbf300d-47c2-5917-8a4d-67b78c44f309
-- title:
--   Is Cech Short Exact: delta Equiv naturality
-- statement:
--   The Is Cech Short Exact construction uses the delta Equiv naturality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/CechFunctor.lean#L116-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/CechNaturality/CechFunctor.lean#L116-L121

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
noncomputable section
open CategoryTheory Opposite TopologicalSpace Limits Abelian AlgebraicGeometry
universe w w' u
variable {X : TopCat.{u}} {ι : Type w} (U : ι → Opens X)
variable {F I Q F' I' Q' : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}} {f : F ⟶ I} {g : I ⟶ Q}
  {f' : F' ⟶ I'} {g' : I' ⟶ Q'} {U}
  (hS : IsCechShortExact U f g) (hS' : IsCechShortExact U f' g')
  (α₁ : F ⟶ F') (α₂ : I ⟶ I') (α₃ : Q ⟶ Q') (h₁₂ : f ≫ α₂ = α₁ ≫ f') (h₂₃ : g ≫ α₃ = α₂ ≫ g')
include h₁₂ h₂₃

theorem GroundTheory.Arith.SchemeCoh.IsCechShortExact.deltaEquiv_naturality (hI : CechAcyclic I U) (hI' : CechAcyclic I' U)
    (m : ℕ) (x : cechH Q U (m + 1)) :
    hS'.deltaEquiv hI' m (cechHMap U α₃ (m + 1) x) =
      cechHMap U α₁ (m + 2) (hS.deltaEquiv hI m x) := by sorry
