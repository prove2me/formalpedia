-- Prove2me | Theorems.hex_db.hex_41.Thm_Formalism_L2_SG_PoincareInHH_Cut_card_epsS_false
-- name    : Formalism.L2.SG.PoincareInHH.Cut.card_epsS_false
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:27:15.568392+00:00
-- url     : https://prove2.me/theorems/db415340-0fc6-47b2-855e-37bd3621a3bf
-- title:
--   Cut: card eps S false
-- statement:
--   The Cut construction uses the card eps S false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L176-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L176-L196

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace ComplexConjugate
open Matrix Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut

theorem Formalism.L2.SG.PoincareInHH.Cut.card_epsS_false (R : Formalism.BasicNotions.Ranks) : (univ.filter fun i : Fin R.r => epsS R i = false).card = R.rS + 1 := by sorry
