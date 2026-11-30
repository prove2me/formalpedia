-- Prove2me | Theorems.hex_c2.hex_29.Thm_PI_LocHerm_OProj_exists_idem
-- name    : PI.LocHerm.OProj.exists_idem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:56:52.534803+00:00
-- url     : https://prove2.me/theorems/c2293443-b12a-4e76-9061-4c8651f08e2f
-- title:
--   OProj: exists idem
-- statement:
--   The OProj construction uses the exists idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalOrderProjection/ProjOfFreeIdem.lean#L139-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalOrderProjection/ProjOfFreeIdem.lean#L139-L161

import Mathlib
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
import Definitions.hex_1a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_ProjOfFreeIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.OProj
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]

theorem PI.LocHerm.OProj.exists_idem [CharZero F] (L : LocE F E) (θ : E) (hc : L.cj θ = -θ) (D : F)
    (hD : θ * θ = algebraMap F E D) (s : F) (hs : s * s = D) (hD0 : D ≠ 0) :
    ∃ e : E, e ∈ L.O ∧ e * e = e ∧ L.cj e = 1 - e := by sorry
