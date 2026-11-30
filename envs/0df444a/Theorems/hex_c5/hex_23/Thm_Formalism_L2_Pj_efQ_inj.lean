-- Prove2me | Theorems.hex_c5.hex_23.Thm_Formalism_L2_Pj_efQ_inj
-- name    : Formalism.L2.Pj.efQ_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:39:01.31479+00:00
-- url     : https://prove2.me/theorems/c523df81-1309-4147-af29-16bfe0939888
-- title:
--   Pj: ef Q inj
-- statement:
--   The Pj construction uses the ef Q inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L375-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HostInt.lean#L375-L401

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
attribute [local instance] Formalism.L2.Pj.instStarModuleHost

theorem Formalism.L2.Pj.efQ_inj (hP : Formalism.BasicNotions.FactPrincipalDatum) (D : D7) (j : ℕ) (hI : DatInt D j) :
    Function.Injective (intForm (efQ D j) hI) := by sorry
