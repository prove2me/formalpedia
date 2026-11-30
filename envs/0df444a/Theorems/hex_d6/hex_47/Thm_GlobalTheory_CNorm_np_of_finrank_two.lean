-- Prove2me | Theorems.hex_d6.hex_47.Thm_GlobalTheory_CNorm_np_of_finrank_two
-- name    : GlobalTheory.CNorm.np_of_finrank_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:31:05.674083+00:00
-- url     : https://prove2.me/theorems/d647bb04-d268-41e5-9d68-ffcf071fcefd
-- title:
--   CNorm: np of finrank two
-- statement:
--   The CNorm construction uses the np of finrank two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfFinrankTwo.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/NpOfFinrankTwo.lean#L59-L65

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_84.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NpOfFinrankTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.np_of_finrank_two : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], Module.finrank F E = 2 → NP F E := by sorry
