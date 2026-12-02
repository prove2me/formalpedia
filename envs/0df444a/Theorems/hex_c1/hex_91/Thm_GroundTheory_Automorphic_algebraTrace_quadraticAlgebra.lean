-- Prove2me | Theorems.hex_c1.hex_91.Thm_GroundTheory_Automorphic_algebraTrace_quadraticAlgebra
-- name    : GroundTheory.Automorphic.algebraTrace_quadraticAlgebra
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:57:09.30694+00:00
-- url     : https://prove2.me/theorems/c191b1a9-2f74-5e6c-bfc3-716a2330fe98
-- title:
--   Automorphic: algebra Trace quadratic Algebra
-- statement:
--   The Automorphic construction uses the algebra Trace quadratic Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianLocalForms.lean#L15-L20

import Mathlib
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_30.hex_4a.Def_GroundTheory_AutomorphicForms_UnitaryGroupScheme
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct
variable {F : Type*} [Field F] (a : F)

theorem GroundTheory.Automorphic.algebraTrace_quadraticAlgebra (z : QuadraticAlgebra F a 0) :
    Algebra.trace F (QuadraticAlgebra F a 0) z = 2 * z.re := by sorry
