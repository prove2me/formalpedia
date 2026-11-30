-- Prove2me | Theorems.hex_a6.hex_d6.Thm_Formalism_LT_LTL_prod_const_pow
-- name    : Formalism.LT.LTL.prod_const_pow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T09:13:53.521639+00:00
-- url     : https://prove2.me/theorems/a6d6af4c-9d46-4080-ad75-2b12c1760e0c
-- title:
--   LTL: prod const pow
-- statement:
--   The LTL construction uses the prod const pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/LTLemma.lean#L135-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/LTLemma.lean#L135-L136

import Definitions.hex_ba.hex_20.Def_Formalism_TorsionNormIteration_LTLemma
import Definitions.hex_34.hex_3e.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_InvInt
import Definitions.hex_d6.hex_77.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_MemSpanOfNormLe
import Definitions.hex_ad.hex_2e.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_LTLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
universe u
open Formalism Formalism.LT Formalism.LT.LTL
open Formalism.G Formalism.G.LogCR Formalism.LT.InvIntP
variable {K : Type u} [NormedField K] {ι : Type*}

theorem Formalism.LT.LTL.prod_const_pow (c : K) (d : ι →₀ ℕ) : (d.prod fun _ m => c ^ m) = c ^ d.degree := by sorry
