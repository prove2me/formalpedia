-- Prove2me | Theorems.hex_8c.hex_30.Thm_GlobalTheory_Et_freeOn_cechNerve_exactAt
-- name    : GlobalTheory.Et.freeOn_cechNerve_exactAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:53:54.234905+00:00
-- url     : https://prove2.me/theorems/8c305723-0ec7-5213-a48c-6c00f4147953
-- title:
--   Et: free On cech Nerve exact At
-- statement:
--   The Et construction uses the free On cech Nerve exact At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FreeOnCechNerveExactAt.lean#L109-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FreeOnCechNerveExactAt.lean#L109-L134

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_77.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CechAcyclic
import Definitions.hex_a3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeOnCechNerveExactAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian Simplicial GlobalTheory.Et
universe v u
noncomputable section
open GlobalTheory GlobalTheory.Et

theorem GlobalTheory.Et.freeOn_cechNerve_exactAt {R : Type} [CommRing R] {U V : Scheme.{0}} (π : V ⟶ U) (n : ℕ) :
    ((AlgebraicTopology.alternatingFaceMapComplex (Shv R)).obj
      ((Arrow.mk π).cechNerve ⋙ freeOn R)).ExactAt (n + 1) := by sorry
