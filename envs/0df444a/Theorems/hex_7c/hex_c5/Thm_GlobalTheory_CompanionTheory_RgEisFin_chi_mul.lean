-- Prove2me | Theorems.hex_7c.hex_c5.Thm_GlobalTheory_CompanionTheory_RgEisFin_chi_mul
-- name    : GlobalTheory.CompanionTheory.RgEisFin.chi_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:01:21.513274+00:00
-- url     : https://prove2.me/theorems/7cc52a8f-4032-5369-9afc-17f6d84bdf37
-- title:
--   Rg Eis Fin: chi mul
-- statement:
--   The Rg Eis Fin construction uses the chi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L148-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L148-L169

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisFin
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.RgEisFin.chi_mul {ω : HeckeCharacter k} {M₀ M : ℕ} (hL : Lvl ω M₀ M) (hM : M ≠ 0) (hU : LiftUnit)
    {a b : FiniteAdeleRing (𝓞 k) k} (ha : a ∈ OH k) (hb : b ∈ OH k) :
    chi ω M (a * b) = chi ω M a * chi ω M b := by sorry
