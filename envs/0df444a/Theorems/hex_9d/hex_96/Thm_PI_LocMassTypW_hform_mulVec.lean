-- Prove2me | Theorems.hex_9d.hex_96.Thm_PI_LocMassTypW_hform_mulVec
-- name    : PI.LocMassTypW.hform_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:15:59.82307+00:00
-- url     : https://prove2.me/theorems/9d961207-cfe5-5c6d-90b6-9b7fafb0eb55
-- title:
--   Loc Mass Typ W: hform mul Vec
-- statement:
--   The Loc Mass Typ W construction uses the hform mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/SplitDecomp.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/SplitDecomp.lean#L19-L27

import Definitions.hex_a9.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SatSplit
import Definitions.hex_51.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitDecomp
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {A : Type} [CommRing A] {n : ℕ}

theorem PI.LocMassTypW.hform_mulVec (σ : A →+* A) (J M : Matrix (Fin n) (Fin n) A) (x y : Fin n → A) :
    Formalism.UG.hform σ J (M *ᵥ x) (M *ᵥ y) = Formalism.UG.hform σ (Formalism.UG.cT σ M * J * M) x y := by sorry
