-- Prove2me | Theorems.hex_a6.hex_15.Thm_GlobalTheory_GamFilt_exists_X_sub
-- name    : GlobalTheory.GamFilt.exists_X_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:17:59.75828+00:00
-- url     : https://prove2.me/theorems/a61573bd-f5c9-50c7-93e7-dc53fdf620c9
-- title:
--   Gam Filt: exists X sub
-- statement:
--   The Gam Filt construction uses the exists X sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaActionSubMemSpanPowSucc.lean#L63-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaActionSubMemSpanPowSucc.lean#L63-L77

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_77.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionSubMemSpanPowSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open GlobalTheory GlobalTheory.GamFilt

theorem GlobalTheory.GamFilt.exists_X_sub {O : Type*} [CommRing O] (F : PowerSeries O) (p : ℕ) (c : O)
    (h0 : PowerSeries.constantCoeff F = 0) (h1 : PowerSeries.coeff 1 F = 1 + p * c) :
    ∃ h : PowerSeries O, F - PowerSeries.X =
      PowerSeries.X * ((p : PowerSeries O) * PowerSeries.C c + PowerSeries.X * h) := by sorry
