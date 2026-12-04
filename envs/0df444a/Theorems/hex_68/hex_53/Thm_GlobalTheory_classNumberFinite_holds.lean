-- Prove2me | Theorems.hex_68.hex_53.Thm_GlobalTheory_classNumberFinite_holds
-- name    : GlobalTheory.classNumberFinite_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:17.078004+00:00
-- url     : https://prove2.me/theorems/685360a5-bfbc-5636-ac2d-6df4553f172f
-- title:
--   Global Theory: class Number Finite holds
-- statement:
--   The Global Theory construction uses the class Number Finite holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ClassNumberFiniteHolds.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ClassNumberFiniteHolds.lean#L11-L27

import Mathlib
import Definitions.hex_01.hex_c8.Def_Formalism_UnipotentAdelicQuotients_ClassNumberFinite
import Definitions.hex_52.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ClassNumberFiniteIntegralLevelClosedSubgroupGLStatement
import Definitions.hex_65.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsCompactIntegralPointsFiniteAdelicAlgebraicGrouStatement
import Definitions.hex_af.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CompactMeetsFinitelyManyLeftCosetsOpenStatement
import Definitions.hex_c5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ClassNumberFiniteHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.classNumberFinite_holds : HeckeCharacterZeroLocus.ClassNumberFinite := by sorry
