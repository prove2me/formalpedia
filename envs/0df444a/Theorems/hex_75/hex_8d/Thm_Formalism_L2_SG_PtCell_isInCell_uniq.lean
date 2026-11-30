-- Prove2me | Theorems.hex_75.hex_8d.Thm_Formalism_L2_SG_PtCell_isInCell_uniq
-- name    : Formalism.L2.SG.PtCell.isInCell_uniq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:51:06.481306+00:00
-- url     : https://prove2.me/theorems/758d8f8e-d695-41cf-9ccd-b15e468599ef
-- title:
--   Pt Cell: is In Cell uniq
-- statement:
--   The Pt Cell construction uses the is In Cell uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PtCellUniq.lean#L291-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PtCellUniq.lean#L291-L306

import Mathlib
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_f4.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpUMul
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PtCell
open Matrix
variable {K : Type*} [Field K] {N : ℕ}
open Formalism.MainNotions.S

theorem Formalism.L2.SG.PtCell.isInCell_uniq {Z : Matrix (Fin N) (Fin N) K} {p q : Point K N} (hp : IsInCell Z p) (hq : IsInCell Z q) :
    p = q := by sorry
