-- Prove2me | Theorems.hex_93.hex_8d.Thm_PI_LocMassTypL_ratV_smul
-- name    : PI.LocMassTypL.ratV_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:45:10.902265+00:00
-- url     : https://prove2.me/theorems/938d22b8-d450-5120-8ad6-e9f3e9fa4bc0
-- title:
--   Loc Mass Typ L: rat V smul
-- statement:
--   The Loc Mass Typ L construction uses the rat V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/LocalLatticeOfGlobal.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/LocalLatticeOfGlobal.lean#L28-L30

import Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
import Definitions.hex_23.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LocalLatticeOfGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
  PI.LocMassTypW
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] {n : ℕ}

theorem PI.LocMassTypL.ratV_smul (a : E) (x : Fin n → E) :
    ratV (F := F) R (a • x) = inclR (F := F) R a • ratV (F := F) R x := by sorry
