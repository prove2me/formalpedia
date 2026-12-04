-- Prove2me | Theorems.hex_c5.hex_16.Thm_GlobalTheory_SymLevelInv_red_mul_inv
-- name    : GlobalTheory.SymLevelInv.red_mul_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:25:00.539492+00:00
-- url     : https://prove2.me/theorems/c516cdac-2797-53a0-be97-443ed0ec9a2f
-- title:
--   Sym Level Inv: red mul inv
-- statement:
--   The Sym Level Inv construction uses the red mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L270-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L270-L281

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {P q}

theorem GlobalTheory.SymLevelInv.red_mul_inv {k₀ rS r t n : ℕ}
    {g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)} (hg : g ∈ JGsym P q k₀ rS r t n 0) (p p' : ℕ) (hp : p < n) :
    ∑ l ∈ Finset.range n, redP P (mat g p l) *
      redP P (mat (g⁻¹ : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)) l p') = if p = p' then 1 else 0 := by sorry
