-- Prove2me | Theorems.hex_60.hex_82.Thm_GlobalTheory_RowTypeInv_ent_mul
-- name    : GlobalTheory.RowTypeInv.ent_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:24:30.942404+00:00
-- url     : https://prove2.me/theorems/608253a2-cd0a-508d-923e-2d3f1406e7f0
-- title:
--   Row Type Inv: ent mul
-- statement:
--   The Row Type Inv construction uses the ent mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L171-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L171-L192

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory
open GlobalTheory.RowTypeInv
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
omit [NumberField E] [StarRing E]

theorem GlobalTheory.RowTypeInv.ent_mul {N : ℕ} (g : Sp E N ≃ₗ[E] Sp E N) (p p' : ℕ) (hp : p < N) (hp' : p' < N) :
    ∑ l ∈ Finset.range N, ent g.toLinearMap p l * ent (g⁻¹).toLinearMap l p' = if p = p' then 1 else 0 := by sorry
