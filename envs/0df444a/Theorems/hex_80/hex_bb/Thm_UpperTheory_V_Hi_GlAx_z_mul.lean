-- Prove2me | Theorems.hex_80.hex_bb.Thm_UpperTheory_V_Hi_GlAx_z_mul
-- name    : UpperTheory.V.Hi.GlAx.z_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:20:54.252462+00:00
-- url     : https://prove2.me/theorems/80bbd2d5-64e2-5032-bb53-000969702124
-- title:
--   Gl Ax: z mul
-- statement:
--   The Gl Ax construction uses the z mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L366-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L366-L371

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem UpperTheory.V.Hi.GlAx.z_mul (o : Fin n → ℤ) : ∃ m : ℕ, (glData k n).z ^ m * upow k n o ∈ (glData k n).P := by sorry
