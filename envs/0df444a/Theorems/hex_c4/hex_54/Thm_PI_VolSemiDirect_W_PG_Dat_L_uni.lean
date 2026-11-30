-- Prove2me | Theorems.hex_c4.hex_54.Thm_PI_VolSemiDirect_W_PG_Dat_L_uni
-- name    : PI.VolSemiDirect.W.PG.Dat.L_uni
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:07:24.607618+00:00
-- url     : https://prove2.me/theorems/c45433a4-0986-45df-b365-d2bdb5add3ce
-- title:
--   Dat: L uni
-- statement:
--   The Dat construction uses the L uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ModUni.lean#L16-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ModUni.lean#L16-L74

import Mathlib
import Definitions.hex_2f.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModVec
import Definitions.hex_65.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModUni
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.PG
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
open PI.VolSemiDirect.W.PG.Dat
variable {D : Dat A n r}

theorem PI.VolSemiDirect.W.PG.Dat.L_uni (H : D.Hyp) {w : Fin r → n → A} {s : Fin r → Fin r → A} (hw : ∀ a, IsW D (w a))
    (hs : ∀ a b, s a b + D.σA (s b a) + D.h (w a) (w b) = 0) : D.Uni (D.L w s) := by sorry
