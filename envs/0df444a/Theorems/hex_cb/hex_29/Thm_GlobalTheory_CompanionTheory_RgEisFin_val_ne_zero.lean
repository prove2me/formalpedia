-- Prove2me | Theorems.hex_cb.hex_29.Thm_GlobalTheory_CompanionTheory_RgEisFin_val_ne_zero
-- name    : GlobalTheory.CompanionTheory.RgEisFin.val_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:01:32.411569+00:00
-- url     : https://prove2.me/theorems/cb295a78-52d9-5cb1-bc8e-077eb71f6185
-- title:
--   Rg Eis Fin: val ne zero
-- statement:
--   The Rg Eis Fin construction uses the val ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L62-L63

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

theorem GlobalTheory.CompanionTheory.RgEisFin.val_ne_zero (ω : HeckeCharacter k) (u : (FiniteAdeleRing (𝓞 k) k)ˣ) : val ω u ≠ 0 := by sorry
