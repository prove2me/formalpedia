-- Prove2me | Theorems.hex_a7.hex_b0.Thm_GlobalTheory_ExactCoboundaryTriple_exists_triple
-- name    : GlobalTheory.ExactCoboundaryTriple.exists_triple
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:23:32.705162+00:00
-- url     : https://prove2.me/theorems/a7b06301-090f-51b5-ac28-f8dac5d354ad
-- title:
--   Exact Coboundary Triple: exists triple
-- statement:
--   The Exact Coboundary Triple construction uses the exists triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstCohomologyVanishesOfIsRelAcyclic.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstCohomologyVanishesOfIsRelAcyclic.lean#L16-L28

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_16.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CharChPartZero_10787869fc9fde81
import Definitions.hex_ee.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCohomologyVanishesOfIsRelAcyclic
import Theorems.hex_83.hex_e4.Thm_GlobalTheory_AbLaw_CechOne_exists_triple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.ExactCoboundaryTriple

theorem GlobalTheory.ExactCoboundaryTriple.exists_triple {κ : Type} [LinearOrder κ] {t : Finset κ} (ht : t.card = 3) :
    ∃ i j k, i < j ∧ j < k ∧ t = {i, j, k} := by sorry
