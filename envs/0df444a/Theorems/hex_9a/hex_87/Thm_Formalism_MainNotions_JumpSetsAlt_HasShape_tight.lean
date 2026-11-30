-- Prove2me | Theorems.hex_9a.hex_87.Thm_Formalism_MainNotions_JumpSetsAlt_HasShape_tight
-- name    : Formalism.MainNotions.JumpSetsAlt.HasShape.tight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:11:01.305129+00:00
-- url     : https://prove2.me/theorems/9a8726d8-b37e-551d-99c6-6f92d1b1569a
-- title:
--   Has Shape: tight
-- statement:
--   The Has Shape construction uses the tight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JumpSets.lean#L120-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JumpSets.lean#L120-L134

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.JumpSetsAlt
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.UG TensorProduct Finset NumberField IsDedekindDomain

theorem Formalism.MainNotions.JumpSetsAlt.HasShape.tight {N kc t m : ℕ} {U : Fin N → ℤ} {sh : ShapeData} (hU : Antitone U) (hk : 0 < kc)
    (h : HasShape kc t m U sh) :
    HasShape kc t m U (tightSh kc U sh) ∧ sh.xm ≤ (tightSh kc U sh).xm ∧ (tightSh kc U sh).xp ≤ sh.xp := by sorry
