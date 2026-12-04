-- Prove2me | Theorems.hex_bc.hex_16.Thm_GlobalTheory_RowTypeInv_mem_flagG
-- name    : GlobalTheory.RowTypeInv.mem_flagG
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:05:56.054225+00:00
-- url     : https://prove2.me/theorems/bc16711b-fab6-59f9-9a8e-0fb093fa4871
-- title:
--   Row Type Inv: mem flag G
-- statement:
--   The Row Type Inv construction uses the mem flag G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L153-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L153-L159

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

theorem GlobalTheory.RowTypeInv.mem_flagG (k₀ n s : ℕ) (v : Sp E (n + 0)) :
    v ∈ flagG P q k₀ n 0 s ↔
      ∀ l : Fin (n + 0), IntAt P (((q : E) ^ (if s ≤ l.1 then 1 else 0 : ℤ))⁻¹ * v l) := by sorry
