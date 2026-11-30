-- Prove2me | Theorems.hex_ad.hex_aa.Thm_Formalism_L2_SG_WuDecayPf_integrable_gW
-- name    : Formalism.L2.SG.WuDecayPf.integrable_gW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:42:28.431106+00:00
-- url     : https://prove2.me/theorems/adaa7d2c-3390-545e-aaca-f9f71dc36a1d
-- title:
--   Wu Decay Pf: integrable g W
-- statement:
--   The Wu Decay Pf construction uses the integrable g W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L85-L91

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

theorem Formalism.L2.SG.WuDecayPf.integrable_gW (hC : CoefWeighted X) (v : InfinitePlace X.B.I.F) :
    Integrable (gW X v) (Formalism.REAL.muG (X.B.I.ε v)) := by sorry
