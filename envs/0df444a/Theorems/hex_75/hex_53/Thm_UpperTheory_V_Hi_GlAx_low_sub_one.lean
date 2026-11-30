-- Prove2me | Theorems.hex_75.hex_53.Thm_UpperTheory_V_Hi_GlAx_low_sub_one
-- name    : UpperTheory.V.Hi.GlAx.low_sub_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:11:22.236092+00:00
-- url     : https://prove2.me/theorems/7553356e-5bb8-59f3-9444-29ad462ead92
-- title:
--   Gl Ax: low sub one
-- statement:
--   The Gl Ax construction uses the low sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L84-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L84-L90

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

theorem UpperTheory.V.Hi.GlAx.low_sub_one {R : Type} [CommRing R] {n : ℕ} {g : GL (Fin n) R}
    (hg : g ∈ (unipB R (Fin n)).comap (GlobalTheory.CuspRep.invT n R)) {i j : Fin n}
    (h : i ≤ j) : (g.val - 1) i j = 0 := by sorry
