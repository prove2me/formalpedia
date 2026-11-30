-- Prove2me | Theorems.hex_52.hex_79.Thm_Formalism_MainNotions_V_Lang_mem_Ine
-- name    : Formalism.MainNotions.V.Lang.mem_Ine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:39:08.537639+00:00
-- url     : https://prove2.me/theorems/5279b98f-fb79-4b8c-8c46-8d88e7f4e7c9
-- title:
--   Lang: mem Ine
-- statement:
--   The Lang construction uses the mem Ine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/ScaledValuations/ValuationApplyLtOneIff.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/ScaledValuations/ValuationApplyLtOneIff.lean#L73-L74

import Definitions.hex_78.hex_31.Def_Formalism_ConjugateSelfDual_Statement
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Lang
open Formalism.ConjugateSelfDual
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]

theorem Formalism.MainNotions.V.Lang.mem_Ine {A : ValuationSubring (Ω)} {σ : G F Ω} :
    σ ∈ Ine (F := F) A ↔ σ ∈ Inertia (F := F) A := by sorry
