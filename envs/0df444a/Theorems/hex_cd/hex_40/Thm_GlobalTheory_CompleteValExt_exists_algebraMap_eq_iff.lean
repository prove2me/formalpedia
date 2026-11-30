-- Prove2me | Theorems.hex_cd.hex_40.Thm_GlobalTheory_CompleteValExt_exists_algebraMap_eq_iff
-- name    : GlobalTheory.CompleteValExt.exists_algebraMap_eq_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:33:50.306441+00:00
-- url     : https://prove2.me/theorems/cd406623-5dd9-57f8-a22f-b06f98e55cce
-- title:
--   Complete Val Ext: exists algebra Map eq iff
-- statement:
--   The Complete Val Ext construction uses the exists algebra Map eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteAndIntegral.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteAndIntegral.lean#L16-L29

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_ac.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAndIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsDedekindDomain IsLocalRing Formalism.L2.Pj
open GlobalTheory GlobalTheory.CompleteValExt
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K]
  [IsFractionRing V K]

theorem GlobalTheory.CompleteValExt.exists_algebraMap_eq_iff (x : K) : (∃ a : V, algebraMap V K a = x) ↔ 0 ≤ vV V x := by sorry
