-- Prove2me | Theorems.hex_b5.hex_78.Thm_GlobalTheory_IsoPull_hasSatGL_of_ringEquiv
-- name    : GlobalTheory.IsoPull.hasSatGL_of_ringEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T22:48:06.34015+00:00
-- url     : https://prove2.me/theorems/b5787838-fd27-537a-995a-645de1e815e8
-- title:
--   Iso Pull: has Sat GL of ring Equiv
-- statement:
--   The Iso Pull construction uses the has Sat GL of ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BaseChangeIsomorphicFields.lean#L67-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BaseChangeIsomorphicFields.lean#L67-L102

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseChangeIsomorphicFields
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open Formalism.UG GlobalTheory.LFun GlobalTheory.PRep
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] {n : ℕ}
  {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 M)}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.IsoPull.hasSatGL_of_ringEquiv (c : v.adicCompletion K ≃+* w.adicCompletion M) (hc : ∀ x, Valued.v (c x) = Valued.v x)
    (hq : qV M w = qV K v) {ρ : Representation ℂ (GL (Fin n) (v.adicCompletion K)) V}
    {ρ' : Representation ℂ (GL (Fin n) (w.adicCompletion M)) W} (T : V ≃ₗ[ℂ] W)
    (hT : ∀ g x, ρ' (GeneralLinearGroup.map c.toRingHom g) (T x) = T (ρ g x)) {B : Multiset ℂˣ}
    (h : HasSatGL v ρ B) : HasSatGL w ρ' B := by sorry
