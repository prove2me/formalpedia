-- Prove2me | Theorems.hex_9b.hex_63.Thm_GlobalTheory_NormOneHilbert90Units_exists_ne_zero_mul_conj_eq_of_unitary
-- name    : GlobalTheory.NormOneHilbert90Units.exists_ne_zero_mul_conj_eq_of_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:49:18.73861+00:00
-- url     : https://prove2.me/theorems/9b637eb2-1f82-5dcc-afa7-9e4abfe7c414
-- title:
--   Norm One Hilbert90 Units: exists ne zero mul conj eq of unitary
-- statement:
--   The Norm One Hilbert90 Units construction uses the exists ne zero mul conj eq of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsNeZeroMulConjEqOfUnitary.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsNeZeroMulConjEqOfUnitary.lean#L17-L38

import Mathlib
import Definitions.hex_36.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KerMtPin
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_00.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntryUnramifiedUnit
import Definitions.hex_d2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharFiniteOrderUnitIdele
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterCmInfinityType
import Definitions.hex_58.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNeZeroMulConjEqOfUnitary
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_8b.hex_c6.Thm_GlobalTheory_Mem_Chr_IsDelta_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Host Formalism.L2.Col Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.NormOneHilbert90Units
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.NormOneHilbert90Units.exists_ne_zero_mul_conj_eq_of_unitary (D : D7) (z : unitary D.host.E) :
    ∃ w : D.host.E, w ≠ 0 ∧ (z : D.host.E) * D.host.conj w = w := by sorry
