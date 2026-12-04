-- Prove2me | Theorems.hex_bd.hex_17.Thm_Formalism_L2_SG_RealObj_Dl_diagonal
-- name    : Formalism.L2.SG.RealObj.Dl_diagonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:27:03.386447+00:00
-- url     : https://prove2.me/theorems/bd173612-13cc-58e9-ae27-69061a51d1d9
-- title:
--   Real Obj: Dl diagonal
-- statement:
--   The Real Obj construction uses the Dl diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/RealObjInhab.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/RealObjInhab.lean#L9-L13

import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_dc.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObjInhab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj

theorem Formalism.L2.SG.RealObj.Dl_diagonal {r : ℕ} (c : Fin (r + 1) → ℂ) (l : ℕ) (hl : l ≤ r + 1) :
    Dl (Matrix.diagonal c) l = ∏ i : Fin l, c (Fin.castLE hl i) := by sorry
