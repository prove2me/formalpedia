-- Prove2me | Theorems.hex_79.hex_b2.Thm_GlobalTheory_MemLoc_image_kerP_pow_separated
-- name    : GlobalTheory.MemLoc.image_kerP_pow_separated
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:55:12.710374+00:00
-- url     : https://prove2.me/theorems/79b299db-2b9e-5dd5-86c6-4147cdfa29a2
-- title:
--   Mem Loc: image ker P pow separated
-- statement:
--   The Mem Loc construction uses the image ker P pow separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AinfKernelPowerClosed.lean#L9-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AinfKernelPowerClosed.lean#L9-L33

import Mathlib
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfQuotFontaineXiPowTorsionFreeSeparatedStatement
import Definitions.hex_bd.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AinfKernelPowerClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc

theorem GlobalTheory.MemLoc.image_kerP_pow_separated : ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (a : Per.Ainf l), (∀ k : ℕ, ∃ b : Per.Ainf l, algebraMap (Per.Ainf l) (Per.AinfP l) (a - ((l : ℕ) : Per.Ainf l) ^ k * b) ∈ Per.kerP l ^ n) → algebraMap (Per.Ainf l) (Per.AinfP l) a ∈ Per.kerP l ^ n := by sorry
