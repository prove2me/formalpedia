-- Prove2me | Theorems.hex_9b.hex_93.Thm_GlobalTheory_GamFilt_X_dvd_sub
-- name    : GlobalTheory.GamFilt.X_dvd_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:19:09.019137+00:00
-- url     : https://prove2.me/theorems/9b9389e1-edd1-5f3a-9c2e-6b49fdc66a25
-- title:
--   Gam Filt: X dvd sub
-- statement:
--   The Gam Filt construction uses the X dvd sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaActionSubMemSpanPowSucc.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GammaActionSubMemSpanPowSucc.lean#L52-L61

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

theorem GlobalTheory.GamFilt.X_dvd_sub {O : Type*} [CommRing O] (g : PowerSeries O →ₐ[O] PowerSeries O)
    (hg : PowerSeries.constantCoeff (g PowerSeries.X) = 0) (a : PowerSeries O) :
    PowerSeries.X ∣ g a - a := by sorry
