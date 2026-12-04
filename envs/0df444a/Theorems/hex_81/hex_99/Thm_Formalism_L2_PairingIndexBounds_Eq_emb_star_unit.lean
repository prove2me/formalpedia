-- Prove2me | Theorems.hex_81.hex_99.Thm_Formalism_L2_PairingIndexBounds_Eq_emb_star_unit
-- name    : Formalism.L2.PairingIndexBounds.Eq.emb_star_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:48:49.32567+00:00
-- url     : https://prove2.me/theorems/819966ee-04ed-53a0-bddc-4249ebe5a34e
-- title:
--   Eq: emb star unit
-- statement:
--   The Eq construction uses the emb star unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/CharacterFactorUnitaryAction.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/CharacterFactorUnitaryAction.lean#L51-L55

import Definitions.hex_97.hex_7a.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdealAlt
import Definitions.hex_8c.hex_a7.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_CharacterFactorUnitaryAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : D7}

theorem Formalism.L2.PairingIndexBounds.Eq.emb_star_unit (τ : D.what₂.Tau) (x : D.host.E) (hx : letI := D.host.cmStar; x * star x = 1) :
    (letI := D.host.cmStar; TaylorLogMetric.embT D τ (star x)) = (TaylorLogMetric.embT D τ x)⁻¹ := by sorry
