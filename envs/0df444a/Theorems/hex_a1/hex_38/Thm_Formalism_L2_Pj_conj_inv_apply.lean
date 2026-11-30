-- Prove2me | Theorems.hex_a1.hex_38.Thm_Formalism_L2_Pj_conj_inv_apply
-- name    : Formalism.L2.Pj.conj_inv_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:49:42.251178+00:00
-- url     : https://prove2.me/theorems/a138f987-99ac-56f8-8498-5ddc0ba9ef9c
-- title:
--   Pj: conj inv apply
-- statement:
--   The Pj construction uses the conj inv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L120-L121

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
attribute [local instance] Formalism.L2.Pj.instStarUnitaryHost

theorem Formalism.L2.Pj.conj_inv_apply (D : D7) (x : D.host.E) : (D.host.conj⁻¹ : D.host.E ≃ₐ[ℚ] D.host.E) x = D.host.conj x := by sorry
