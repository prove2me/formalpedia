-- Prove2me | Theorems.hex_73.hex_e9.Thm_P2M_Formalism_L2_SG_WuDecayPf_normInf_nonneg__19724dd81ef0
-- name    : P2M_Formalism_L2_SG_WuDecayPf_normInf_nonneg__19724dd81ef0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:57:40.495232+00:00
-- url     : https://prove2.me/theorems/73e96aed-b357-578c-aa23-ada6a88ebc8c
-- title:
--   P2 M Formalism L2 SG Wu Decay Pf norm Inf nonneg  19724dd81ef0: P2 M Formalism L2 SG Wu Decay Pf norm Inf nonneg  19724dd81ef0
-- statement:
--   The P2 M Formalism L2 SG Wu Decay Pf norm Inf nonneg  19724dd81ef0 construction uses the P2 M Formalism L2 SG Wu Decay Pf norm Inf nonneg  19724dd81ef0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L261-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L261-L262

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

theorem P2M_Formalism_L2_SG_WuDecayPf_normInf_nonneg__19724dd81ef0 (g : X.B.I.Ginf) : 0 ≤ normInf X g := by sorry

alias «Formalism».«L2».«SG».«WuDecayPf».«normInf_nonneg'» := P2M_Formalism_L2_SG_WuDecayPf_normInf_nonneg__19724dd81ef0
