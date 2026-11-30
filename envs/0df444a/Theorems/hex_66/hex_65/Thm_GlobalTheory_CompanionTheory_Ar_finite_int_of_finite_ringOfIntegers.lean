-- Prove2me | Theorems.hex_66.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_finite_int_of_finite_ringOfIntegers
-- name    : GlobalTheory.CompanionTheory.Ar.finite_int_of_finite_ringOfIntegers
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:30:11.521405+00:00
-- url     : https://prove2.me/theorems/6665ecd4-5edb-5c82-adb4-1ce572deff4e
-- title:
--   Ar: finite int of finite ring Of Integers
-- statement:
--   The Ar construction uses the finite int of finite ring Of Integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FreeIntOfProjectiveRingOfIntegers.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FreeIntOfProjectiveRingOfIntegers.lean#L11-L13

import Mathlib
import Definitions.hex_f3.hex_c2.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ProIsoAt
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProIsometryOfLocalIsometriesStatement
import Definitions.hex_b5.hex_64.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmProjectiveModulePairingPStatement
import Definitions.hex_62.hex_92.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicIsometryEquivarianceStatement
import Definitions.hex_4d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FreeIntOfProjectiveRingOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.finite_int_of_finite_ringOfIntegers (E : Type) [Field E] [NumberField E] (L : Type) [AddCommGroup L]
    [Module (𝓞 E) L] [Module.Finite (𝓞 E) L] : Module.Finite ℤ L := by sorry
