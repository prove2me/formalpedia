-- Prove2me | Theorems.hex_ad.hex_73.Thm_PI_VolSemiDirect_W_PG_Dat_L_e
-- name    : PI.VolSemiDirect.W.PG.Dat.L_e
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:48:46.054041+00:00
-- url     : https://prove2.me/theorems/ad73e077-6ae5-46f5-b405-97fdbd216923
-- title:
--   Dat: L e
-- statement:
--   The Dat construction uses the L e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ReflectionFixesNormal.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ReflectionFixesNormal.lean#L16-L19

import Mathlib
import Definitions.hex_2f.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModVec
import Definitions.hex_cc.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ReflectionFixesNormal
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

theorem PI.VolSemiDirect.W.PG.Dat.L_e (H : D.Hyp) (w : Fin r → n → A) (s : Fin r → Fin r → A) (a : Fin r) :
    D.L w s (D.e a) = D.e a := by sorry
