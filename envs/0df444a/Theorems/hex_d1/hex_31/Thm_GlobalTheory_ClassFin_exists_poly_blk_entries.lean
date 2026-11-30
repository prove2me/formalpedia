-- Prove2me | Theorems.hex_d1.hex_31.Thm_GlobalTheory_ClassFin_exists_poly_blk_entries
-- name    : GlobalTheory.ClassFin.exists_poly_blk_entries
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:05:16.712524+00:00
-- url     : https://prove2.me/theorems/d131a7d4-55db-5330-94e8-c5ff783c96c5
-- title:
--   Class Fin: exists poly blk entries
-- statement:
--   The Class Fin construction uses the exists poly blk entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMultiplierDescendBlockDiagPartOfRatIdempot.lean#L64-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsMultiplierDescendBlockDiagPartOfRatIdempot.lean#L64-L80

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_38.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsNilpotentTmulSubTmulOfConstOnFibresStatement
import Definitions.hex_18.hex_57.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCommonDenominatorNilpotentCoboundaryStatement
import Definitions.hex_80.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsMultiplierDescendBlockDiagPartOfRatIdempot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.exists_poly_blk_entries {ι : Type} [Fintype ι] [DecidableEq ι] (e : Matrix ι ι ℚ) :
    ∃ q : ι × ι → MvPolynomial (ι × ι) ℂ, ∀ (x : Matrix ι ι ℂ) (ij : ι × ι),
      MvPolynomial.aeval (fun kl : ι × ι => x kl.1 kl.2) (q ij) = blk e x ij.1 ij.2 := by sorry
