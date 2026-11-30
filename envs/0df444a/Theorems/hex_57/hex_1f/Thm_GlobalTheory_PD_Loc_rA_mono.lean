-- Prove2me | Theorems.hex_57.hex_1f.Thm_GlobalTheory_PD_Loc_rA_mono
-- name    : GlobalTheory.PD.Loc.rA_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:12.438761+00:00
-- url     : https://prove2.me/theorems/571f8d0e-0ee3-5d2e-8304-4c14b02dd7d4
-- title:
--   Loc: r A mono
-- statement:
--   The Loc construction uses the r A mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemStandardOpenCoordinateRingIffLocalizationChar.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemStandardOpenCoordinateRingIffLocalizationChar.lean#L15-L16

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_47.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStandardOpenCoordinateRingIffLocalizationChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Loc
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} {x : Fin (d + 1) → F}

theorem GlobalTheory.PD.Loc.rA_mono {I J : Finset (Fin (d + 1))} (h : I ⊆ J) : rA k x I ≤ rA k x J := by sorry
