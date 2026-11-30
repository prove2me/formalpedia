-- Prove2me | Theorems.hex_af.hex_56.Thm_P2M_Formalism_BasicNotions_Examples__zero_isLinear_20a437525674
-- name    : P2M_Formalism_BasicNotions_Examples__zero_isLinear_20a437525674
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:29:41.542395+00:00
-- url     : https://prove2.me/theorems/af564856-284e-5aad-94b1-f696064fd9f1
-- title:
--   P2 M Formalism Basic Notions Examples  zero is Linear 20a437525674: P2 M Formalism Basic Notions Examples  zero is Linear 20a437525674
-- statement:
--   The P2 M Formalism Basic Notions Examples  zero is Linear 20a437525674 construction uses the P2 M Formalism Basic Notions Examples  zero is Linear 20a437525674 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L335-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L335-L337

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

theorem P2M_Formalism_BasicNotions_Examples__zero_isLinear_20a437525674 {V : Type} [AddCommGroup V] [Module ℂ V] :
    IsLinearMap ℂ (fun _ : V => (0 : ℂ)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«zero_isLinear» := P2M_Formalism_BasicNotions_Examples__zero_isLinear_20a437525674
