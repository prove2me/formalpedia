-- Prove2me | Theorems.hex_53.hex_6d.Thm_P2M_Formalism_L2_SG_WuDecayPf_uMat_mul__3b8edb87d747
-- name    : P2M_Formalism_L2_SG_WuDecayPf_uMat_mul__3b8edb87d747
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:21:31.893022+00:00
-- url     : https://prove2.me/theorems/536d54b0-ad93-440e-bd23-86649e31f596
-- title:
--   P2 M Formalism L2 SG Wu Decay Pf u Mat mul  3b8edb87d747: P2 M Formalism L2 SG Wu Decay Pf u Mat mul  3b8edb87d747
-- statement:
--   The P2 M Formalism L2 SG Wu Decay Pf u Mat mul  3b8edb87d747 construction uses the P2 M Formalism L2 SG Wu Decay Pf u Mat mul  3b8edb87d747 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L34-L35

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

theorem P2M_Formalism_L2_SG_WuDecayPf_uMat_mul__3b8edb87d747 {n : ℕ} {ε : Fin n → Bool} (a b : Formalism.REAL.UJ ε) : uMat (a * b) = uMat a * uMat b := by sorry

alias «Formalism».«L2».«SG».«WuDecayPf».«uMat_mul'» := P2M_Formalism_L2_SG_WuDecayPf_uMat_mul__3b8edb87d747
