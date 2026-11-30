-- Prove2me | Theorems.hex_b3.hex_22.Thm_UpperTheory_HF_discr_K
-- name    : UpperTheory.HF.discr_K
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T15:44:10.623418+00:00
-- url     : https://prove2.me/theorems/b3220dbf-e58d-45e0-b148-3f8b624607fa
-- title:
--   HF: discr K
-- statement:
--   The HF construction uses the discr K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/DiscrK.lean#L74-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/DiscrK.lean#L74-L101

import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffDefs
import Definitions.hex_a5.hex_79.Def_Formalism_DirichletDensity_DirichletDensityProofs_QuadDiscr
import Definitions.hex_d5.hex_66.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiscrK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Ideal Formalism.HC Formalism.FrobeniusOrbits
open scoped Pointwise

theorem UpperTheory.HF.discr_K :
    ∀ {φ : Frame} (H : HostAx φ), (discr H.K).natAbs = H.d ∧ ∃ s : 𝓞 H.E, (s : H.E) = H.sqd ∧ (differentIdeal ℤ (𝓞 H.K)).map (algebraMap (𝓞 H.K) (𝓞 H.E)) = span {s} ∧ differentIdeal ℤ (𝓞 H.E) = differentIdeal (𝓞 H.K) (𝓞 H.E) * span {s} := by sorry
