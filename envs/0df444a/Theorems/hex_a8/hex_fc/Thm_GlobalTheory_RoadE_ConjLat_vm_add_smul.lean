-- Prove2me | Theorems.hex_a8.hex_fc.Thm_GlobalTheory_RoadE_ConjLat_vm_add_smul
-- name    : GlobalTheory.RoadE.ConjLat.vm_add_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:06:24.499112+00:00
-- url     : https://prove2.me/theorems/a8fcd34e-c7e7-56ff-a56a-ed531373a794
-- title:
--   Conj Lat: vm add smul
-- statement:
--   The Conj Lat construction uses the vm add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistLattice.lean#L181-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistLattice.lean#L181-L185

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeDecompositionOfIdeleApprox
import Definitions.hex_af.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HilbFam GlobalTheory.WpFam GlobalTheory.QFam ReciprocityTheory.ChartRestriction.L1
open scoped UpperHalfPlane nonZeroDivisors Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.RoadE GlobalTheory.RoadE.ConjLat
variable {F : Type} [Field F] [NumberField F]
omit [NumberField F]

theorem GlobalTheory.RoadE.ConjLat.vm_add_smul (x z : Fin 2 → F) (a : 𝓞 F) (P : Matrix (Fin 2) (Fin 2) ℤ) :
    vm (x + a • z) P = vm x P + a • vm z P := by sorry
