-- Prove2me | Theorems.hex_bc.hex_4a.Thm_GlobalTheory_TwSys_aeval_gen_sub_one_surjective
-- name    : GlobalTheory.TwSys.aeval_gen_sub_one_surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:55:18.225808+00:00
-- url     : https://prove2.me/theorems/bc4ad399-167a-49f5-9162-edaf89c9acf6
-- title:
--   Tw Sys: aeval gen sub one surjective
-- statement:
--   The Tw Sys construction uses the aeval gen sub one surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisTwistedSelmerAuxprimesOfMatrixAndBounds.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisTwistedSelmerAuxprimesOfMatrixAndBounds.lean#L11-L33

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwSys
open Classical

theorem GlobalTheory.TwSys.aeval_gen_sub_one_surjective (O : Type) [CommRing O] (n : ℕ) [NeZero n] (ι : Type) [Fintype ι] :
    Function.Surjective (MvPolynomial.aeval (R := O) fun q : ι =>
      MonoidAlgebra.of O (Multiplicative (ι → ZMod n)) (Multiplicative.ofAdd (Pi.single q 1)) - 1) := by sorry
