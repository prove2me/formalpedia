-- Prove2me | Theorems.hex_6d.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_HT_fg_inf_restrictScalars_of_integers
-- name    : GlobalTheory.CompanionTheory.Ar.HT.fg_inf_restrictScalars_of_integers
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:06:26.809305+00:00
-- url     : https://prove2.me/theorems/6d861e1c-8efc-44ac-8c1f-728ec2eb1c43
-- title:
--   HT: fg inf restrict Scalars of integers
-- statement:
--   The HT construction uses the fg inf restrict Scalars of integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FgInfRestrictScalarsOfIntegers.lean#L7-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FgInfRestrictScalarsOfIntegers.lean#L7-L49

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_b3.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FgInfRestrictScalarsOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT

theorem GlobalTheory.CompanionTheory.Ar.HT.fg_inf_restrictScalars_of_integers (C : Type) [Field C] (v : Valuation C NNReal) (O : Type)
    [CommRing O] [Algebra O C] (hv : v.Integers O) (V : Type) [AddCommGroup V] [Module C V]
    [Module O V] [IsScalarTower O C V] (L : Submodule O V) (U : Submodule C V) (hL : L.FG) :
    (L ⊓ U.restrictScalars O).FG := by sorry
