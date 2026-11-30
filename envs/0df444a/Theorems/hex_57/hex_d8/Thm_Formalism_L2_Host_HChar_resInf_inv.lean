-- Prove2me | Theorems.hex_57.hex_d8.Thm_Formalism_L2_Host_HChar_resInf_inv
-- name    : Formalism.L2.Host.HChar.resInf_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:50:26.211042+00:00
-- url     : https://prove2.me/theorems/57d8edbc-c933-5b85-b0c0-ab6b58f4f5ab
-- title:
--   HChar: res Inf inv
-- statement:
--   The HChar construction uses the res Inf inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharUniq.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharUniq.lean#L37-L39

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

theorem Formalism.L2.Host.HChar.resInf_inv (χ : HChar L) (w : InfinitePlace F) (k : Fˣ) :
    (χ⁻¹).resInf w k = (χ.resInf w k)⁻¹ := by sorry
