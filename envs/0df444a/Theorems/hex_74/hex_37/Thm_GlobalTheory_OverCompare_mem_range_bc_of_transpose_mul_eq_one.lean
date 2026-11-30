-- Prove2me | Theorems.hex_74.hex_37.Thm_GlobalTheory_OverCompare_mem_range_bc_of_transpose_mul_eq_one
-- name    : GlobalTheory.OverCompare.mem_range_bc_of_transpose_mul_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:08:02.757777+00:00
-- url     : https://prove2.me/theorems/7437bb25-72e6-5fd2-ab31-50a2a82f0a8d
-- title:
--   Over Compare: mem range bc of transpose mul eq one
-- statement:
--   The Over Compare construction uses the mem range bc of transpose mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemRangeBcOfTransposeMulEqOne.lean#L11-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemRangeBcOfTransposeMulEqOne.lean#L11-L28

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_71.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemRangeBcOfTransposeMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
open scoped TensorProduct
open GlobalTheory GlobalTheory.OverCompare

theorem GlobalTheory.OverCompare.mem_range_bc_of_transpose_mul_eq_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {n : Type} [Fintype n] [DecidableEq n] (A B : GL n S)
    (hAB : (A : Matrix n n S)ᵀ * (B : Matrix n n S) = 1) (hA : A ∈ (bc (n := n) f).range) :
    B ∈ (bc (n := n) f).range := by sorry
