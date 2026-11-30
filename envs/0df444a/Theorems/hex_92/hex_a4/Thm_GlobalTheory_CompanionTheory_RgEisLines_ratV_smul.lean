-- Prove2me | Theorems.hex_92.hex_a4.Thm_GlobalTheory_CompanionTheory_RgEisLines_ratV_smul
-- name    : GlobalTheory.CompanionTheory.RgEisLines.ratV_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:01:58.729553+00:00
-- url     : https://prove2.me/theorems/92a41f0d-a499-573b-89ce-335f6f9b68bc
-- title:
--   Rg Eis Lines: rat V smul
-- statement:
--   The Rg Eis Lines construction uses the rat V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatVSmul.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RatVSmul.lean#L178-L181

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_5f.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisLines
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RgEisLines.ratV_smul (a : kˣ) (w : ι → k) :
    ratV (a • w) = algebraMap k 𝔸[k] a • (ratV w : ι → 𝔸[k]) := by sorry
