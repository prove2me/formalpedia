-- Prove2me | Theorems.hex_be.hex_a4.Thm_Formalism_L2_Host_HChar_resInf_mul
-- name    : Formalism.L2.Host.HChar.resInf_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:59:25.216057+00:00
-- url     : https://prove2.me/theorems/bea491dc-8464-4ea1-9a0d-d718a8f5339a
-- title:
--   HChar: res Inf mul
-- statement:
--   The HChar construction uses the res Inf mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharUniq.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharUniq.lean#L33-L35

import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [NumberField F] [Algebra F L]
open Formalism.L2.Host.HChar

theorem Formalism.L2.Host.HChar.resInf_mul (χ χ' : HChar L) (w : InfinitePlace F) (k : Fˣ) :
    (χ * χ').resInf w k = χ.resInf w k * χ'.resInf w k := by sorry
