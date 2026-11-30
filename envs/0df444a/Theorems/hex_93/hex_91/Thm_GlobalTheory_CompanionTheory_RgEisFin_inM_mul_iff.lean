-- Prove2me | Theorems.hex_93.hex_91.Thm_GlobalTheory_CompanionTheory_RgEisFin_inM_mul_iff
-- name    : GlobalTheory.CompanionTheory.RgEisFin.inM_mul_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:01:31.165881+00:00
-- url     : https://prove2.me/theorems/93917dfc-3b9d-5474-b829-d9ab6893d16a
-- title:
--   Rg Eis Fin: in M mul iff
-- statement:
--   The Rg Eis Fin construction uses the in M mul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L220-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L220-L230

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

theorem GlobalTheory.CompanionTheory.RgEisFin.inM_mul_iff {M : ℕ} {t y : FiniteAdeleRing (𝓞 k) k} {u : (FiniteAdeleRing (𝓞 k) k)ˣ}
    (hu : u ∈ finiteIntegralUnits k) (ht : InM M (t - (u : FiniteAdeleRing (𝓞 k) k)))
    (hy : y ∈ OH k) (ht' : t ∈ OH k) : InM M (t * y) ↔ InM M y := by sorry
