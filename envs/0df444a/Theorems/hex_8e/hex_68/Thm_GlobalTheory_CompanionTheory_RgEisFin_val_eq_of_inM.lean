-- Prove2me | Theorems.hex_8e.hex_68.Thm_GlobalTheory_CompanionTheory_RgEisFin_val_eq_of_inM
-- name    : GlobalTheory.CompanionTheory.RgEisFin.val_eq_of_inM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:01:31.413493+00:00
-- url     : https://prove2.me/theorems/8e684ab5-e60e-54aa-9e58-854ff7d2126a
-- title:
--   Rg Eis Fin: val eq of in M
-- statement:
--   The Rg Eis Fin construction uses the val eq of in M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L68-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOfChiNeZero.lean#L68-L86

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

theorem GlobalTheory.CompanionTheory.RgEisFin.val_eq_of_inM {ω : HeckeCharacter k} {M₀ : ℕ}
    (hc : ∀ u ∈ finiteIntegralUnits k, InM M₀ ((u : FiniteAdeleRing (𝓞 k) k) - 1) →
      ω.toIdele (ofFinite u) = 1)
    {u u' : (FiniteAdeleRing (𝓞 k) k)ˣ} (hu : u ∈ finiteIntegralUnits k)
    (hu' : u' ∈ finiteIntegralUnits k)
    (h : InM M₀ ((u : FiniteAdeleRing (𝓞 k) k) - (u' : FiniteAdeleRing (𝓞 k) k))) :
    val ω u = val ω u' := by sorry
