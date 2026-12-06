-- Prove2me | Theorems.hex_72.hex_3a.Thm_GlobalTheory_IsoPull_hasSat_pullSub
-- name    : GlobalTheory.IsoPull.hasSat_pullSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:50:45.97237+00:00
-- url     : https://prove2.me/theorems/723a9d24-cdb9-51bc-b17c-327578eb5bdc
-- title:
--   Iso Pull: has Sat pull Sub
-- statement:
--   The Iso Pull construction uses the has Sat pull Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BaseChangeIsomorphicFields.lean#L360-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BaseChangeIsomorphicFields.lean#L360-L368

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseChangeIsomorphicFields
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix
open GlobalTheory.CuspRep
open scoped ContDiff
open GlobalTheory GlobalTheory.IsoPull
variable {K M : Type} [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M]
  {a : ℕ} (e : K ≃+* M)

theorem GlobalTheory.IsoPull.hasSat_pullSub {π : CuspSub M a} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 M)}
    (hw : Over e v w) {B : Multiset ℂˣ} (h : (CG.mk π).HasSat w B) : (CG.mk (pullSub e π)).HasSat v B := by sorry
