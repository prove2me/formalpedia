-- Prove2me | Theorems.hex_af.hex_4e.Thm_UpperTheory_V_Lib_Small_conj_diagonal
-- name    : UpperTheory.V.Lib.Small.conj_diagonal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T14:40:19.822416+00:00
-- url     : https://prove2.me/theorems/af4eac6d-743a-5e53-8d5b-bef434bafaa0
-- title:
--   Small: conj diagonal
-- statement:
--   The Small construction uses the conj diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IntegralityNearIdentity/EqOneOfNear.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IntegralityNearIdentity/EqOneOfNear.lean#L26-L29

import Mathlib
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraAlt
import Definitions.hex_9e.hex_9f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqOneOfNear
import Definitions.hex_e3.hex_0c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraBis
import Definitions.hex_a0.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MirabolicColumnBlock
import Definitions.hex_e0.hex_7a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FinitelyGeneratedModPow
import Definitions.hex_1a.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IntegralityNearIdentity_EqOneOfNear
import Theorems.hex_3b.hex_c0.Thm_UpperTheory_Reformulated_B_MirabolicColumnBlock_conj_diagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Lib UpperTheory.V.Lib.Small

theorem UpperTheory.V.Lib.Small.conj_diagonal {K : Type} [Field K] {n : ℕ} (d : Fin n → K) (hd : Function.Injective d)
    (M : Matrix (Fin n) (Fin n) K) (hM : M.charpoly = ∏ a, (Polynomial.X - Polynomial.C (d a))) :
    ∃ h : GL (Fin n) K, ((h⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * M * h = Matrix.diagonal d := by sorry
