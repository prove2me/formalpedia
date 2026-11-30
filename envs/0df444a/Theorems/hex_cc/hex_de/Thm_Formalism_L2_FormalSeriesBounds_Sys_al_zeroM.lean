-- Prove2me | Theorems.hex_cc.hex_de.Thm_Formalism_L2_FormalSeriesBounds_Sys_al_zeroM
-- name    : Formalism.L2.FormalSeriesBounds.Sys.al_zeroM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T04:29:31.474434+00:00
-- url     : https://prove2.me/theorems/ccdeebd7-1c2a-4284-b624-645ff2b87db7
-- title:
--   Sys: al zero M
-- statement:
--   The Sys construction uses the al zero M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LemmaMLin.lean#L398-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LemmaMLin.lean#L398-L401

import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_df.hex_df.Def_Formalism_FrobeniusBaseCase_BaseCaseFalseGeneral
import Definitions.hex_ea.hex_fe.Def_Formalism_LocalToGlobal_CharacterGerms_LemmaMLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open MvPowerSeries
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.BaseCaseIdentities (OrdGE NoConst)
variable {C : Type} [Field C] {V : VF C} {d : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {Xc : Cart V d I J} (S : Sys Xc)

theorem Formalism.L2.FormalSeriesBounds.Sys.al_zeroM (c k : I) : S.al c 0 k = S.tan c k := by sorry
