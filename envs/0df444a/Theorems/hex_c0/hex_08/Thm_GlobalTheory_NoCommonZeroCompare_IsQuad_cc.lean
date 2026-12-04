-- Prove2me | Theorems.hex_c0.hex_08.Thm_GlobalTheory_NoCommonZeroCompare_IsQuad_cc
-- name    : GlobalTheory.NoCommonZeroCompare.IsQuad.cc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:42:56.386546+00:00
-- url     : https://prove2.me/theorems/c008322f-aa62-53ed-b97b-aed6853840f8
-- title:
--   Is Quad: cc
-- statement:
--   The Is Quad construction uses the cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormGeneratorIffPrincipal.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormGeneratorIffPrincipal.lean#L23-L25

import Mathlib
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BarTorsionGenerators
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SplitOfFactorisation
import Definitions.hex_31.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TransvectionEq
import Definitions.hex_11.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormGeneratorIffPrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NoCommonZeroCompare
variable {R : Type} [CommRing R] {c : R →+* R} {w : R} {k : ℤ} {d : ℕ}

theorem GlobalTheory.NoCommonZeroCompare.IsQuad.cc (h : IsQuad c w k d) (x : R) : c (c x) = x := by sorry
