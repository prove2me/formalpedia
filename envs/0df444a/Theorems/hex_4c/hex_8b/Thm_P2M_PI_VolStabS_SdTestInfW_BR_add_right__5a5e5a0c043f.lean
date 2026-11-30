-- Prove2me | Theorems.hex_4c.hex_8b.Thm_P2M_PI_VolStabS_SdTestInfW_BR_add_right__5a5e5a0c043f
-- name    : P2M_PI_VolStabS_SdTestInfW_BR_add_right__5a5e5a0c043f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:58.173854+00:00
-- url     : https://prove2.me/theorems/4c8bb560-c96c-59d9-be5e-eb4091108e3e
-- title:
--   P2 M PI Vol Stab S Sd Test Inf W BR add right  5a5e5a0c043f: P2 M PI Vol Stab S Sd Test Inf W BR add right  5a5e5a0c043f
-- statement:
--   The P2 M PI Vol Stab S Sd Test Inf W BR add right  5a5e5a0c043f construction uses the P2 M PI Vol Stab S Sd Test Inf W BR add right  5a5e5a0c043f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SdTestInf.lean#L257-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SdTestInf.lean#L257-L259

import Mathlib
import Definitions.hex_50.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdUniq
import Definitions.hex_5b.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfAll
import Definitions.hex_7b.hex_2a.Def_Lemmata_FunctionAtZero_FZero
import Definitions.hex_bf.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdTestInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open PI.VolStabS.SdTestInfW
open MeasureTheory Complex Filter Topology
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.AdicCompletionValuation PI.VolFromSW SdUniqW
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]

theorem P2M_PI_VolStabS_SdTestInfW_BR_add_right__5a5e5a0c043f (σ : E →ₐ[F] E) {M n : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (X Y Y' : Fin n → Fin M → R ⊗[F] E) : BR R σ J X (Y + Y') = BR R σ J X Y + BR R σ J X Y' := by sorry

alias «PI».«VolStabS».«SdTestInfW».«BR_add_right'» := P2M_PI_VolStabS_SdTestInfW_BR_add_right__5a5e5a0c043f
