-- Prove2me | Theorems.hex_59.hex_3f.Thm_GlobalTheory_AICIff_root_mem_range
-- name    : GlobalTheory.AICIff.root_mem_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:25:22.583265+00:00
-- url     : https://prove2.me/theorems/593fd651-4131-5908-9a97-e3c96ecf67cd
-- title:
--   AICIff: root mem range
-- statement:
--   The AICIff construction uses the root mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicPolynomialsHaveRootsIffIntegrallyClosedAlgC.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicPolynomialsHaveRootsIffIntegrallyClosedAlgC.lean#L8-L31

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_b5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicPolynomialsHaveRootsIffIntegrallyClosedAlgC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.AICIff
open Polynomial

theorem GlobalTheory.AICIff.root_mem_range {D K : Type} [CommRing D] [Nontrivial D] [CommRing K] [IsDomain K] [Algebra D K]
    (h : AIC D) : ∀ (n : ℕ) (p : D[X]), p.Monic → p.natDegree = n →
      ∀ x : K, aeval x p = 0 → ∃ y : D, algebraMap D K y = x := by sorry
