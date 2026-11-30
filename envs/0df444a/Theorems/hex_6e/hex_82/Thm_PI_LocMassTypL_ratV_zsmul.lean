-- Prove2me | Theorems.hex_6e.hex_82.Thm_PI_LocMassTypL_ratV_zsmul
-- name    : PI.LocMassTypL.ratV_zsmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:44:44.280308+00:00
-- url     : https://prove2.me/theorems/6e82a574-4204-5b65-b3ce-af06d6b8481e
-- title:
--   Loc Mass Typ L: rat V zsmul
-- statement:
--   The Loc Mass Typ L construction uses the rat V zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/LocalLatticeOfGlobal.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/LocalLatticeOfGlobal.lean#L25-L26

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

theorem PI.LocMassTypL.ratV_zsmul (m : ℤ) (x : Fin n → E) : ratV (F := F) R (m • x) = m • ratV (F := F) R x := by sorry
