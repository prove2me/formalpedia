-- Prove2me | Theorems.hex_8f.hex_c1.Thm_UpperTheory_V_Hi_GlAx_conj_low
-- name    : UpperTheory.V.Hi.GlAx.conj_low
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:18:35.491723+00:00
-- url     : https://prove2.me/theorems/8fc1eb1a-7798-507d-b59c-5c0e3836a167
-- title:
--   Gl Ax: conj low
-- statement:
--   The Gl Ax construction uses the conj low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L71-L75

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

theorem UpperTheory.V.Hi.GlAx.conj_low {R : Type} [CommRing R] {n : ℕ} (t : Fin n → Rˣ) {g : GL (Fin n) R}
    (hg : g ∈ (unipB R (Fin n)).comap (GlobalTheory.CuspRep.invT n R)) :
    diagT R (Fin n) t * g * (diagT R (Fin n) t)⁻¹ ∈ (unipB R (Fin n)).comap (GlobalTheory.CuspRep.invT n R) := by sorry
