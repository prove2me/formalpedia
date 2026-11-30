-- Prove2me | Theorems.hex_53.hex_70.Thm_GlobalTheory_UPel_HT_EtLev_latQuot_free
-- name    : GlobalTheory.UPel.HT.EtLev.latQuot_free
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:51:22.016785+00:00
-- url     : https://prove2.me/theorems/53709325-d75c-5285-adde-bf96c0cf693c
-- title:
--   Et Lev: lat Quot free
-- statement:
--   The Et Lev construction uses the lat Quot free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatLocalResidueTensorInjective.lean#L31-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatLocalResidueTensorInjective.lean#L31-L48

import Mathlib
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_5d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapComp
import Definitions.hex_b6.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjPiQuotPowKerEqStatement
import Definitions.hex_cf.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLaRingOfIntegersStatement
import Definitions.hex_0a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalResidueTensorInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev

theorem GlobalTheory.UPel.HT.EtLev.latQuot_free : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (w0 : Ideal (𝓞 D.F)) (r : ℕ),
    w0.IsMaximal →
    ∃ g : D.La →+ (Fin (D.m * D.n) → 𝓞 D.F ⧸ w0 ^ r), Function.Surjective g ∧
      (∀ (c : 𝓞 D.F) (x : D.La), g (algebraMap (𝓞 D.F) D.O c • x) = Ideal.Quotient.mk (w0 ^ r) c • g x) ∧
      ∀ x, g x = 0 ↔ x ∈ GlobalTheory.UPel.HT.EtLev.wSub D w0 r := by sorry
