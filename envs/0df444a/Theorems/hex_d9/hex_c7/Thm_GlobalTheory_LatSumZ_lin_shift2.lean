-- Prove2me | Theorems.hex_d9.hex_c7.Thm_GlobalTheory_LatSumZ_lin_shift2
-- name    : GlobalTheory.LatSumZ.lin_shift2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:17:17.838129+00:00
-- url     : https://prove2.me/theorems/d9c70c9d-94af-5212-9bb6-83a893d0222d
-- title:
--   Lat Sum Z: lin shift2
-- statement:
--   The Lat Sum Z construction uses the lin shift2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SummableRegularizedEisensteinLatticeTerm.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SummableRegularizedEisensteinLatticeTerm.lean#L40-L44

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_3a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SecondDifferenceInvPowBoundStatement
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableRegularizedEisensteinLatticeTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.LatSumZ

theorem GlobalTheory.LatSumZ.lin_shift2 (τ : ℍ) (x v : ℤ × ℤ) (r' r : ℕ) :
    (((x + (r' : ℤ) • v + (r : ℤ) • v).1 : ℤ) : ℂ) * (τ : ℂ) + (((x + (r' : ℤ) • v + (r : ℤ) • v).2 : ℤ) : ℂ)
      = ((x.1 : ℂ) * τ + x.2) + (r' : ℂ) * ((v.1 : ℂ) * τ + v.2) + (r : ℂ) * ((v.1 : ℂ) * τ + v.2) := by sorry
