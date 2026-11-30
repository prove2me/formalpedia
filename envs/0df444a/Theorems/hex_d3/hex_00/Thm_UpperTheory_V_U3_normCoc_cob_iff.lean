-- Prove2me | Theorems.hex_d3.hex_00.Thm_UpperTheory_V_U3_normCoc_cob_iff
-- name    : UpperTheory.V.U3.normCoc_cob_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:41.46176+00:00
-- url     : https://prove2.me/theorems/d3008ae0-2786-4f4b-af2c-f70a7be64195
-- title:
--   U3: norm Coc cob iff
-- statement:
--   The U3 construction uses the norm Coc cob iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/NormCob.lean#L30-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/NormCob.lean#L30-L103

import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_88.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_NormCob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.U3

theorem UpperTheory.V.U3.normCoc_cob_iff :
    ∀ {G R : Type} [Group G] [CommRing R] (r : G →* GG 3 R) (c g₁ : G) (X : Matrix (Fin 3) (Fin 3) R), IsUnit (2 : R) → (r c).right = -1 → (r g₁).right = 1 →
      Normalised c g₁ r → IsUnit (zeta c g₁ r) → (NormCoc c g₁ r (cob r X) ↔ X ∈ unitaryThreeTorusLieAlgebra R) := by sorry
