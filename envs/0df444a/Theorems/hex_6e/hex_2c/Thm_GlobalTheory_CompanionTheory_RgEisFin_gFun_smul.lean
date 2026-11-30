-- Prove2me | Theorems.hex_6e.hex_2c.Thm_GlobalTheory_CompanionTheory_RgEisFin_gFun_smul
-- name    : GlobalTheory.CompanionTheory.RgEisFin.gFun_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:01:26.90357+00:00
-- url     : https://prove2.me/theorems/6e2c2e0d-ceaf-5832-bd49-b0fb0f412289
-- title:
--   Rg Eis Fin: g Fun smul
-- statement:
--   The Rg Eis Fin construction uses the g Fun smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L241-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L241-L261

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

theorem GlobalTheory.CompanionTheory.RgEisFin.gFun_smul {ι : Type} [Fintype ι] {ω : HeckeCharacter k} {M₀ M : ℕ} (hL : Lvl ω M₀ M)
    (hM : M ≠ 0) (hU : LiftUnit) (i₀ : ι) {v : ι → FiniteAdeleRing (𝓞 k) k} (hv : Prim v)
    (t : FiniteAdeleRing (𝓞 k) k) :
    gFun ω M i₀ (t • v) = chi ω M t * gFun ω M i₀ v := by sorry
