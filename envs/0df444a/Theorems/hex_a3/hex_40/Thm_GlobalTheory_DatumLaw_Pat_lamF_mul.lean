-- Prove2me | Theorems.hex_a3.hex_40.Thm_GlobalTheory_DatumLaw_Pat_lamF_mul
-- name    : GlobalTheory.DatumLaw.Pat.lamF_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:44:43.750838+00:00
-- url     : https://prove2.me/theorems/a34062e0-bb8f-58b9-a8df-44fb97a34112
-- title:
--   Pat: lam F mul
-- statement:
--   The Pat construction uses the lam F mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L201-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L201-L218

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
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
variable {K : Type} [Field K]

theorem GlobalTheory.DatumLaw.Pat.lamF_mul (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) (hk : k ≤ r) {j : ℕ} (ha : r + j * t ≤ a)
    (hA : Pat k rS r t a A) (hB : Pat k rS r t a B)
    (hC : ∀ p p', p < a → p' < a → C p p' = ∑ l ∈ Finset.range a, A p l * B l p') :
    lamF ψ χ k r t j C = lamF ψ χ k r t j A * lamF ψ χ k r t j B := by sorry
