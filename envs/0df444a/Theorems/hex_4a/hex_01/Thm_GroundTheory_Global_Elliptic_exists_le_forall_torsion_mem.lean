-- Prove2me | Theorems.hex_4a.hex_01.Thm_GroundTheory_Global_Elliptic_exists_le_forall_torsion_mem
-- name    : GroundTheory.Global.Elliptic.exists_le_forall_torsion_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:56:07.543964+00:00
-- url     : https://prove2.me/theorems/4a011c60-4710-5e49-a81e-0f3c068ce430
-- title:
--   Elliptic: exists le forall torsion mem
-- statement:
--   The Elliptic construction uses the exists le forall torsion mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFields.lean#L121-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFields.lean#L121-L159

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
variable {K : Type*} [Field K] [Algebra K ℂ]

theorem GroundTheory.Global.Elliptic.exists_le_forall_torsion_mem (L₀ : IntermediateField K ℂ) [FiniteDimensional K L₀]
    (A : WeierstrassCurve L₀) [A.IsElliptic] {m : ℕ} (hm : m ≠ 0) :
    ∃ M : IntermediateField K ℂ, FiniteDimensional K M ∧ L₀ ≤ M ∧
      ∀ (x y : ℂ) (h : (A.baseChange ℂ).toAffine.Nonsingular x y),
        m • (Point.some x y h : (A.baseChange ℂ).toAffine.Point) = 0 → x ∈ M ∧ y ∈ M := by sorry
