-- Prove2me | Theorems.hex_da.hex_9c.Thm_P2M_Formalism_BasicNotions_Examples__jZero_basis_93fa4003ffee
-- name    : P2M_Formalism_BasicNotions_Examples__jZero_basis_93fa4003ffee
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:29:28.269362+00:00
-- url     : https://prove2.me/theorems/da9c6219-c0a0-5784-9464-4ab1b2b21510
-- title:
--   P2 M Formalism Basic Notions Examples  j Zero basis 93fa4003ffee: P2 M Formalism Basic Notions Examples  j Zero basis 93fa4003ffee
-- statement:
--   The P2 M Formalism Basic Notions Examples  j Zero basis 93fa4003ffee construction uses the P2 M Formalism Basic Notions Examples  j Zero basis 93fa4003ffee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L329-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L329-L333

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField
variable (Tau : Type) [Fintype Tau]
variable (T : ℕ) [hT : Fact T.Prime]
variable (K : Type) [Field K] [NumberField K] [StarRing K]

theorem P2M_Formalism_BasicNotions_Examples__jZero_basis_93fa4003ffee (embLL : K →+* ℂ) :
    LinearIndependent ℂ (fun i => jZero K embLL ((zeroHLat K).b i)) ∧
      Submodule.span ℂ (Set.range (fun i => jZero K embLL ((zeroHLat K).b i))) = ⊤ := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«jZero_basis» := P2M_Formalism_BasicNotions_Examples__jZero_basis_93fa4003ffee
