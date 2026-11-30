-- Prove2me | Theorems.hex_ca.hex_1a.Thm_GlobalTheory_Shin_CosetFourier_geom_sum_root_of_unity
-- name    : GlobalTheory.Shin.CosetFourier.geom_sum_root_of_unity
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:09:27.378079+00:00
-- url     : https://prove2.me/theorems/ca1a0395-53d5-45c8-9d1d-30286f26c20e
-- title:
--   Coset Fourier: geom sum root of unity
-- statement:
--   The Coset Fourier construction uses the geom sum root of unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierSumsCosetsSemidirectCyclic.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierSumsCosetsSemidirectCyclic.lean#L14-L18

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierSumsCosetsSemidirectCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.CosetFourier

theorem GlobalTheory.Shin.CosetFourier.geom_sum_root_of_unity {w : ℂ} {n : ℕ} (hw : w ^ n = 1) :
    ∑ a ∈ Finset.range n, w ^ a = if w = 1 then (n : ℂ) else 0 := by sorry
