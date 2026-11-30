-- Prove2me | Theorems.hex_96.hex_ea.Thm_Formalism_L2_Pj_cmHost_imaginaryGenerator_ne_zero
-- name    : Formalism.L2.Pj.cmHost_imaginaryGenerator_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:37:23.783358+00:00
-- url     : https://prove2.me/theorems/96eac831-633b-4063-823f-35e4932e8b10
-- title:
--   Pj: cm Host imaginary Generator ne zero
-- statement:
--   The Pj construction uses the cm Host imaginary Generator ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L144-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L144-L148

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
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

theorem Formalism.L2.Pj.cmHost_imaginaryGenerator_ne_zero (hP : Formalism.BasicNotions.FactPrincipalDatum) (D : D7) : D.host.xi0 ≠ 0 := by sorry
