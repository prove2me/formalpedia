-- Prove2me | Theorems.hex_d1.hex_11.Thm_GlobalTheory_TraceClasses_norm_pi
-- name    : GlobalTheory.TraceClasses.norm_pi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:12:58.118914+00:00
-- url     : https://prove2.me/theorems/d1111d90-6dd8-5854-9a30-6a9cdd153ff6
-- title:
--   Trace Classes: norm pi
-- statement:
--   The Trace Classes construction uses the norm pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInfiniteDecomp.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInfiniteDecomp.lean#L17-L31

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_5c.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAA
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceClasses

theorem GlobalTheory.TraceClasses.norm_pi {A ι : Type} [Field A] [Fintype ι] {B : ι → Type} [∀ i, CommRing (B i)]
    [∀ i, Algebra A (B i)] [∀ i, Module.Finite A (B i)] (x : ∀ i, B i) :
    Algebra.norm A x = ∏ i, Algebra.norm A (x i) := by sorry
