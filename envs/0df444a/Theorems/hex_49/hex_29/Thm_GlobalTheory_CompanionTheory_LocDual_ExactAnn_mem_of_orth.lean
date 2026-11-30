-- Prove2me | Theorems.hex_49.hex_29.Thm_GlobalTheory_CompanionTheory_LocDual_ExactAnn_mem_of_orth
-- name    : GlobalTheory.CompanionTheory.LocDual.ExactAnn.mem_of_orth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:21.04108+00:00
-- url     : https://prove2.me/theorems/49295d7d-baca-53ab-98d7-a41295e273be
-- title:
--   Exact Ann: mem of orth
-- statement:
--   The Exact Ann construction uses the mem of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/MemOfMkMemRange.lean#L15-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/MemOfMkMemRange.lean#L15-L47

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_a9.hex_58.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_MemOfMkMemRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.ExactAnn
variable {k : Type*} [Field k]

theorem GlobalTheory.CompanionTheory.LocDual.ExactAnn.mem_of_orth {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [FiniteDimensional k X] [FiniteDimensional k Y] (Φ : X →ₗ[k] Y →ₗ[k] k)
    (hL : ∀ x, (∀ y, Φ x y = 0) → x = 0) (hR : ∀ y, (∀ x, Φ x y = 0) → y = 0)
    (Sx : Submodule k X) (Sy : Submodule k Y) (horth : ∀ x ∈ Sx, ∀ y ∈ Sy, Φ x y = 0)
    (hdim : finrank k X ≤ finrank k Sx + finrank k Sy) (x : X) (hx : ∀ y ∈ Sy, Φ x y = 0) :
    x ∈ Sx := by sorry
