-- Prove2me | Theorems.hex_94.hex_d2.Thm_GroundTheory_Global_Elliptic_pointCongr_symm_pointCongr
-- name    : GroundTheory.Global.Elliptic.pointCongr_symm_pointCongr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:01:05.673552+00:00
-- url     : https://prove2.me/theorems/94d2ba75-959a-5e2f-881f-d9f9e8c6b2b7
-- title:
--   Elliptic: point Congr symm point Congr
-- statement:
--   The Elliptic construction uses the point Congr symm point Congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFrobenius.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFrobenius.lean#L29-L32

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_24.hex_e1.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
import Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
import Definitions.hex_35.hex_a2.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremPointHom
import Definitions.hex_b0.hex_d8.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremReduction
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Definitions.hex_d3.hex_fe.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFrobenius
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
open NumberField Module IsDedekindDomain IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
  GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {F : Type*} [Field F] [DecidableEq F]

theorem GroundTheory.Global.Elliptic.pointCongr_symm_pointCongr {V₁ V₂ : WeierstrassCurve F} (e : V₁ = V₂)
    (X : V₁.toAffine.Point) : pointCongr e.symm (pointCongr e X) = X := by sorry
