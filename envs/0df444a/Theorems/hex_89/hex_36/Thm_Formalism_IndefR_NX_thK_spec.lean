-- Prove2me | Theorems.hex_89.hex_36.Thm_Formalism_IndefR_NX_thK_spec
-- name    : Formalism.IndefR.NX.thK_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:19:39.133465+00:00
-- url     : https://prove2.me/theorems/89361430-9540-4e2d-81a2-21dd64c0bcf4
-- title:
--   NX: th K spec
-- statement:
--   The NX construction uses the th K spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/Objects.lean#L183-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/Objects.lean#L183-L185

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_ca.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_Objects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField TensorProduct Formalism.BasicNotions
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂} {tw : NTw R H what₂ LL0 N} (S : RatDat tw)

theorem Formalism.IndefR.NX.thK_spec {Dat : Type} (j : ℕ) (σ0 : what₂.LL →+* ℂ) (thC : Dat → S.W j σ0) (h : ThExists S j σ0 thC)
    (d : Dat) : IsThOf S j σ0 (thC d) (thK S j σ0 thC h d) := by sorry
