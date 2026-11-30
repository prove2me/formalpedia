-- Prove2me | Theorems.hex_69.hex_a5.Thm_GlobalTheory_PD_Loc_prod_mem_single
-- name    : GlobalTheory.PD.Loc.prod_mem_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:49:49.31242+00:00
-- url     : https://prove2.me/theorems/69a5c10a-d101-51b9-81fe-f2b35c57f754
-- title:
--   Loc: prod mem single
-- statement:
--   The Loc construction uses the prod mem single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemStandardOpenCoordinateRingIffLocalizationChar.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemStandardOpenCoordinateRingIffLocalizationChar.lean#L18-L20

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

theorem GlobalTheory.PD.Loc.prod_mem_single (I : Finset (Fin (d + 1))) (i : Fin (d + 1)) :
    ∏ j ∈ I, x j / x i ∈ rA k x {i} := by sorry
