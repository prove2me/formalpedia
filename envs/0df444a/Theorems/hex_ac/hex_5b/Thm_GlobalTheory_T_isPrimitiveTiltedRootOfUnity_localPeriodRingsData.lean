-- Prove2me | Theorems.hex_ac.hex_5b.Thm_GlobalTheory_T_isPrimitiveTiltedRootOfUnity_localPeriodRingsData
-- name    : GlobalTheory.T.isPrimitiveTiltedRootOfUnity_localPeriodRingsData
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:51:29.74715+00:00
-- url     : https://prove2.me/theorems/ac5b5c6b-9afb-5bf4-baca-e92d8f216288
-- title:
--   T: is Primitive Tilted Root Of Unity local Period Rings Data
-- statement:
--   The T construction uses the is Primitive Tilted Root Of Unity local Period Rings Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPrimitiveTiltedRootOfUnityLocalPeriodRingsDataStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPrimitiveTiltedRootOfUnityLocalPeriodRingsDataStatement.lean#L8-L9

import Mathlib
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveTiltedRootOfUnityLocalPeriodRingsData
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_89.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveTiltedRootOfUnityLocalPeriodRingsDataStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isPrimitiveTiltedRootOfUnity_localPeriodRingsData : ∀ (l : ℕ) [Fact l.Prime], ∀ C : Core l, IsEps C.ε := by sorry
