-- Prove2me | Theorems.hex_50.hex_52.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_sub_left
-- name    : Formalism.L2.SG.PoincareInHH.Cut.hJ_sub_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:28:30.881293+00:00
-- url     : https://prove2.me/theorems/50528f88-ab82-5d76-bbea-4c0fa5f8bcc2
-- title:
--   Cut: h J sub left
-- statement:
--   The Cut construction uses the h J sub left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L224-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHDef.lean#L224-L225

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.PoincareInHH.Cut.hJ_sub_left {n : ℕ} (ε : Fin n → Bool) (a b c : Fin n → ℂ) : hJ ε (a - b) c = hJ ε a c - hJ ε b c := by sorry
