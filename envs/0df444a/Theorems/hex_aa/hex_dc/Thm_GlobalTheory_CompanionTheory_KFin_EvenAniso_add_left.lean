-- Prove2me | Theorems.hex_aa.hex_dc.Thm_GlobalTheory_CompanionTheory_KFin_EvenAniso_add_left
-- name    : GlobalTheory.CompanionTheory.KFin.EvenAniso.add_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:26:43.141999+00:00
-- url     : https://prove2.me/theorems/aadc548c-e789-56b9-8bee-3ec8e3fc8a86
-- title:
--   Even Aniso: add left
-- statement:
--   The Even Aniso construction uses the add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianValuationSplitCriterion.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianValuationSplitCriterion.lean#L14-L15

import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_af.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianValuationSplitCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.EvenAniso
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {c : R →+* R} {h : V → V → R}

theorem GlobalTheory.CompanionTheory.KFin.EvenAniso.add_left (hH : IsHerm c h) (x y z : V) : h (x + y) z = h x z + h y z := by sorry
