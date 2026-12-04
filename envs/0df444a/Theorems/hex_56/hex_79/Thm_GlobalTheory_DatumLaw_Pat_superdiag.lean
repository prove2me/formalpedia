-- Prove2me | Theorems.hex_56.hex_79.Thm_GlobalTheory_DatumLaw_Pat_superdiag
-- name    : GlobalTheory.DatumLaw.Pat.superdiag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:04:56.984209+00:00
-- url     : https://prove2.me/theorems/56791594-3444-50c8-970a-72fde9248da2
-- title:
--   Pat: superdiag
-- statement:
--   The Pat construction uses the superdiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L137-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L137-L143

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_06.hex_10.Thm_GlobalTheory_SymLevelInv_superdiag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {κ : Type} [CommRing κ]
variable {k rS r t a : ℕ} {A B C : ℕ → ℕ → κ}

theorem GlobalTheory.DatumLaw.Pat.superdiag (ha : r ≤ a) (hA : Pat k rS r t a A) (hB : Pat k rS r t a B)
    (hC : ∀ p p', p < a → p' < a → C p p' = ∑ l ∈ Finset.range a, A p l * B l p') {p : ℕ} (hp : p + 1 < r)
    (hk : p + 1 ≠ k) : C p (p + 1) = A p (p + 1) + B p (p + 1) := by sorry
