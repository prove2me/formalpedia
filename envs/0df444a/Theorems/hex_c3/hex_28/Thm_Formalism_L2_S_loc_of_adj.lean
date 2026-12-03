-- Prove2me | Theorems.hex_c3.hex_28.Thm_Formalism_L2_S_loc_of_adj
-- name    : Formalism.L2.S.loc_of_adj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:54:05.335012+00:00
-- url     : https://prove2.me/theorems/c328145e-0ce2-5a83-85a2-0a8424f87574
-- title:
--   S: loc of adj
-- statement:
--   The S construction uses the loc of adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/EFSymmCont.lean#L116-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/EFSymmCont.lean#L116-L122

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_f7.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_PtEquivApply
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ValuativeRel
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.S

theorem Formalism.L2.S.loc_of_adj (D : D7)
    (h : ∀ p, ∃ s, D.s.atP p = { locC D p with split := s }) :
    ∀ p, Nonempty (LocIso (D.s.atP p) (locC D p)) := by sorry
