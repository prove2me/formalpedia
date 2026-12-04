-- Prove2me | Theorems.hex_59.hex_03.Thm_GlobalTheory_SymLevelMul_superdiag
-- name    : GlobalTheory.SymLevelMul.superdiag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:30:19.067352+00:00
-- url     : https://prove2.me/theorems/59036da2-2d7a-54aa-9fec-d5eb8895ce78
-- title:
--   Sym Level Mul: superdiag
-- statement:
--   The Sym Level Mul construction uses the superdiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L16-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L16-L39

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_17.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrime
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_06.hex_10.Thm_GlobalTheory_SymLevelInv_superdiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.SymLevelMul
open Loc LocE GlobalTheory.SymLevelInv
variable {κ : Type} [CommRing κ]

theorem GlobalTheory.SymLevelMul.superdiag {n k₀ rS r : ℕ} (hr : k₀ + rS < r) (hn : r ≤ n) (A B : ℕ → ℕ → κ)
    (hA : ∀ l p', l < n → p' < r → bd5 k₀ rS (symIdx k₀ rS p') ≤ symIdx k₀ rS l →
      A l p' = if l = p' then 1 else 0)
    (hB : ∀ l p', l < n → p' < r → bd5 k₀ rS (symIdx k₀ rS p') ≤ symIdx k₀ rS l →
      B l p' = if l = p' then 1 else 0)
    (p : ℕ) (hp : p + 1 < r) (hp' : p + 1 ≠ k₀) :
    ∑ l ∈ Finset.range n, A p l * B l (p + 1) = A p (p + 1) + B p (p + 1) := by sorry
