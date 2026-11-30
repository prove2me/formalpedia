-- Prove2me | Theorems.hex_79.hex_61.Thm_P2M_PI_VolStabS_SdTestInfW_pairHerm_add_right__9b120d7dc86e
-- name    : P2M_PI_VolStabS_SdTestInfW_pairHerm_add_right__9b120d7dc86e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:58.595037+00:00
-- url     : https://prove2.me/theorems/79612af7-5dba-543e-a7f7-fd74057101bf
-- title:
--   P2 M PI Vol Stab S Sd Test Inf W pair Herm add right  9b120d7dc86e: P2 M PI Vol Stab S Sd Test Inf W pair Herm add right  9b120d7dc86e
-- statement:
--   The P2 M PI Vol Stab S Sd Test Inf W pair Herm add right  9b120d7dc86e construction uses the P2 M PI Vol Stab S Sd Test Inf W pair Herm add right  9b120d7dc86e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SdTestInf.lean#L261-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SdTestInf.lean#L261-L264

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

theorem P2M_PI_VolStabS_SdTestInfW_pairHerm_add_right__9b120d7dc86e (σ : E →ₐ[F] E) (n : ℕ) (S T U : HermR R σ n) :
    pairHerm R σ n S (T + U) = pairHerm R σ n S T + pairHerm R σ n S U := by sorry

alias «PI».«VolStabS».«SdTestInfW».«pairHerm_add_right'» := P2M_PI_VolStabS_SdTestInfW_pairHerm_add_right__9b120d7dc86e
