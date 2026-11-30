-- Prove2me | Theorems.hex_93.hex_1e.Thm_Formalism_L2_SG_PoincareInHH_Cut_epsS_false_iff
-- name    : Formalism.L2.SG.PoincareInHH.Cut.epsS_false_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:53:58.197125+00:00
-- url     : https://prove2.me/theorems/931e00d1-c2de-4fc4-b7a9-c8720a511c62
-- title:
--   Cut: eps S false iff
-- statement:
--   The Cut construction uses the eps S false iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L171-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L171-L174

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

theorem Formalism.L2.SG.PoincareInHH.Cut.epsS_false_iff (R : Formalism.BasicNotions.Ranks) (i : Fin R.r) :
    epsS R i = false ↔ R.k - 1 ≤ i.val ∧ (i.val - (R.k - 1)) % 2 = 1 := by sorry
