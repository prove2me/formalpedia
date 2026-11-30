-- Prove2me | Theorems.hex_8b.hex_ab.Thm_UpperTheory_V_KL_dedekindSR
-- name    : UpperTheory.V.KL.dedekindSR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:53:31.97675+00:00
-- url     : https://prove2.me/theorems/8baba74b-c433-5517-8772-c9666894db36
-- title:
--   KL: dedekind SR
-- statement:
--   The KL construction uses the dedekind SR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TensorHomCubes/DedekindSR.lean#L50-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TensorHomCubes/DedekindSR.lean#L50-L111

import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_89.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_DedekindSR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.KL

theorem UpperTheory.V.KL.dedekindSR :
    ∀ (R : Type) [CommRing R] [IsDedekindDomain R], StableRangeLe R 2 := by sorry
