-- Prove2me | Theorems.hex_a2.hex_29.Thm_GroundTheory_Global_Elliptic_exists_nsmul_some_algEquiv
-- name    : GroundTheory.Global.Elliptic.exists_nsmul_some_algEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:56:07.440126+00:00
-- url     : https://prove2.me/theorems/a229f343-20b1-5520-9821-b9d8f28d642e
-- title:
--   Elliptic: exists nsmul some alg Equiv
-- statement:
--   The Elliptic construction uses the exists nsmul some alg Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFields.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFields.lean#L32-L45

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_e3.hex_af.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Supersingular
import Definitions.hex_4e.hex_b9.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFields
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
variable {F : Type*} [Field F] [Algebra F ℂ] (A : WeierstrassCurve F)

theorem GroundTheory.Global.Elliptic.exists_nsmul_some_algEquiv (ρ : ℂ ≃ₐ[F] ℂ) {m : ℕ} {x y : ℂ}
    (h : (A.baseChange ℂ).toAffine.Nonsingular x y)
    (hP : m • (Point.some x y h : (A.baseChange ℂ).toAffine.Point) = 0) :
    ∃ h' : (A.baseChange ℂ).toAffine.Nonsingular (ρ x) (ρ y),
      m • (Point.some (ρ x) (ρ y) h' : (A.baseChange ℂ).toAffine.Point) = 0 := by sorry
