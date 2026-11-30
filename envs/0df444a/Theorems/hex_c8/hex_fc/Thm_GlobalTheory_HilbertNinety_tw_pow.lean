-- Prove2me | Theorems.hex_c8.hex_fc.Thm_GlobalTheory_HilbertNinety_tw_pow
-- name    : GlobalTheory.HilbertNinety.tw_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:02:23.882938+00:00
-- url     : https://prove2.me/theorems/c8fce02c-a6f9-57c2-8d50-0cb8f77d0211
-- title:
--   Hilbert Ninety: tw pow
-- statement:
--   The Hilbert Ninety construction uses the tw pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundaryOfNormOneInSubalgebra.lean#L68-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoboundaryOfNormOneInSubalgebra.lean#L68-L80

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_03.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLinearEquivOfPiFinPowFiniteStatement
import Definitions.hex_6a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentSemilinearBijectiveStatement
import Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundaryOfNormOneInSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.HilbertNinety
variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

theorem GlobalTheory.HilbertNinety.tw_pow (s : F' ≃ₐ[F] F') {n : ℕ} (B : Subalgebra F' (Matrix (Fin n) (Fin n) F'))
    (hB : ∀ x ∈ B, x.map s ∈ B) (δ : GL (Fin n) F')
    (hδ : ((δ⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') ∈ B) (j : ℕ) (v : B) :
    (((tw s B hB δ hδ ^ j) v : B) : Matrix (Fin n) (Fin n) F') =
      (v : Matrix (Fin n) (Fin n) F').map ⇑(s ^ j) *
        (((nrmG (galAct F F' n) s j δ)⁻¹ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') := by sorry
