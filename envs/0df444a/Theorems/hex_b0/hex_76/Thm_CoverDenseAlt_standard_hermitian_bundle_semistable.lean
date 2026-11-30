-- Prove2me | Theorems.hex_b0.hex_76.Thm_CoverDenseAlt_standard_hermitian_bundle_semistable
-- name    : CoverDenseAlt.standard_hermitian_bundle_semistable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:08:39.035519+00:00
-- url     : https://prove2.me/theorems/b076dff4-5e87-43cb-8abc-14cc604bdef8
-- title:
--   Cover Dense Alt: standard hermitian bundle semistable
-- statement:
--   The Cover Dense Alt construction uses the standard hermitian bundle semistable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/StandardHermitianBundleSemistable.lean#L201-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/StandardHermitianBundleSemistable.lean#L201-L210

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
import Definitions.hex_af.hex_11.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_StandardHermitianBundleSemistable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]

theorem CoverDenseAlt.standard_hermitian_bundle_semistable : ∀ (K : Type) [Field K] [NumberField K] (r : ℕ), (HermitianBundle.standard K r).slopeMax ≤ 0 ∧ (HermitianBundle.standard K r).normDegree ⊤ = 0 := by sorry
