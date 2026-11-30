-- Prove2me | Theorems.hex_69.hex_85.Thm_Formalism_L2_Fam_DivCQ_mem_QpOf_iff
-- name    : Formalism.L2.Fam.DivCQ.mem_QpOf_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:29:49.137484+00:00
-- url     : https://prove2.me/theorems/69858cd9-bf26-514a-91ca-1e29f1dde153
-- title:
--   Div CQ: mem Qp Of iff
-- statement:
--   The Div CQ construction uses the mem Qp Of iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L114-L115

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}

theorem Formalism.L2.Fam.DivCQ.mem_QpOf_iff (Tp : TupTied D C nch) (hf : XiRamFin Tp) (μ p) :
    p ∈ QpOf Tp hf μ ↔ p.Prime ∧ ∃ w, OverP D.host p w ∧ ¬ (Tp.xi μ).UnrAt w := by sorry
