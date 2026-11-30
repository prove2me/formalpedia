-- Prove2me | Theorems.hex_54.hex_99.Thm_Formalism_L2_SG_WuDecayPf_isClosed_sinfU
-- name    : Formalism.L2.SG.WuDecayPf.isClosed_sinfU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:58:35.997914+00:00
-- url     : https://prove2.me/theorems/5499f219-cfd9-5e01-b162-4ebc9e1f8beb
-- title:
--   Wu Decay Pf: is Closed sinf U
-- statement:
--   The Wu Decay Pf construction uses the is Closed sinf U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L171-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L171-L176

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.WuDecayPf.isClosed_sinfU (u : D.what₂.Word) : IsClosed (X.SinfU u) := by sorry
