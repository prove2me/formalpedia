-- Prove2me | Theorems.hex_65.hex_81.Thm_GlobalTheory_TateTop_tate_h2_of_local_duality
-- name    : GlobalTheory.TateTop.tate_h2_of_local_duality
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:30:34.960325+00:00
-- url     : https://prove2.me/theorems/65812b05-c5d6-56c8-8d9d-ef133ef6e44f
-- title:
--   Tate Top: tate h2 of local duality
-- statement:
--   The Tate Top construction uses the tate h2 of local duality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/H2EquivOfTorsionCharacter.lean#L464-L504
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/H2EquivOfTorsionCharacter.lean#L464-L504

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.TateTop

theorem GlobalTheory.TateTop.tate_h2_of_local_duality (hT : Formalism.GaloisCohomology.LocalTateDualityK) (D : Formalism.BasicNotions.D7) : adm3 D := by sorry
