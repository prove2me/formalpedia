-- Prove2me | Theorems.hex_a8.hex_56.Thm_GlobalTheory_InertSign_aeval_g_P
-- name    : GlobalTheory.InertSign.aeval_g_P
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:44:59.887639+00:00
-- url     : https://prove2.me/theorems/a8560d13-1245-58d5-8d7c-e32469a26f19
-- title:
--   Inert Sign: aeval g P
-- statement:
--   The Inert Sign construction uses the aeval g P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianLatticeLocalUnitaryTwist.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianLatticeLocalUnitaryTwist.lean#L35-L38

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_55.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceKappaOrbitalUnitEqSignedLatticeSumImpo
import Definitions.hex_b7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaSignMultiplicative
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_10.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeLocalUnitaryTwist
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.InertSign
open GlobalTheory.UnitLemma GlobalTheory.InertUnitOrb
variable {K : UQ}

theorem GlobalTheory.InertSign.aeval_g_P (B : InvAlg K) : aeval B.g B.P = 0 := by sorry
