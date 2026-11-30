-- Prove2me | Theorems.hex_55.hex_6d.Thm_UpperTheory_relativeCupProduct_levelwise_compat
-- name    : UpperTheory.relativeCupProduct_levelwise_compat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:06.378873+00:00
-- url     : https://prove2.me/theorems/556d55fd-29cd-5547-b670-d2df9ae2a445
-- title:
--   Upper Theory: relative Cup Product levelwise compat
-- statement:
--   The Upper Theory construction uses the relative Cup Product levelwise compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RelativeCupProductLevelwiseCompat.lean#L55-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/RelativeCupProductLevelwiseCompat.lean#L55-L81

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_47.hex_06.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ColumnExactZeroOfTotalExactOfVerticalZero
import Definitions.hex_07.hex_f2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MemPullbackImageIffFactorsThroughOpen
import Definitions.hex_7c.hex_b8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCupProductLevelwiseCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd

theorem UpperTheory.relativeCupProduct_levelwise_compat :
    ∀ (R : Type) [CommRing R] {I J K : Cx R} (μ : Pair I J K) {X : Scheme.{0}} (U : X.Opens) {E : Spc} (π : E ⟶ sch.obj X) (m : ℤ) (β : Sec (J.X m) X) (p : ℕ)
    (Φ : (famDC (Sub.bot E) I 0).Hom (famDC (Sub.img (E := E) (pullback.fst π (sch.map U.ι))) K m))
    (Ψ : (famDC (Sub.bot (disc.obj (E.obj (op (SimplexCategory.mk p))))) I 0).Hom (famDC (Sub.img (E := disc.obj (E.obj (op (SimplexCategory.mk p)))) (pullback.fst (show disc.obj (E.obj (op (SimplexCategory.mk p))) ⟶ sch.obj X from disc.map (π.app (op (SimplexCategory.mk p)))) (sch.map U.ι))) K m)),
    IsProd μ π β Φ → IsProd μ (show disc.obj (E.obj (op (SimplexCategory.mk p))) ⟶ sch.obj X from disc.map (π.app (op (SimplexCategory.mk p)))) β Ψ → Ψ.TotEx → Φ.ColEx p := by sorry
