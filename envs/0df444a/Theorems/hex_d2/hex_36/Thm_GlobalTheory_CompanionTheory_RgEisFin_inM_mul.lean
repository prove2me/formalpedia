-- Prove2me | Theorems.hex_d2.hex_36.Thm_GlobalTheory_CompanionTheory_RgEisFin_inM_mul
-- name    : GlobalTheory.CompanionTheory.RgEisFin.inM_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:41:49.873633+00:00
-- url     : https://prove2.me/theorems/d236ac24-ba3b-53d3-96b4-bf969fdb3ce4
-- title:
--   Rg Eis Fin: in M mul
-- statement:
--   The Rg Eis Fin construction uses the in M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L37-L40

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

theorem GlobalTheory.CompanionTheory.RgEisFin.inM_mul {M : ℕ} {a x : FiniteAdeleRing (𝓞 k) k} (ha : a ∈ OH k) (hx : InM M x) :
    InM M (a * x) := by sorry
