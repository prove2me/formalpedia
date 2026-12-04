-- Prove2me | Theorems.hex_5d.hex_4a.Thm_GlobalTheory_RowTypeInv_entB_eq
-- name    : GlobalTheory.RowTypeInv.entB_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:24:41.845262+00:00
-- url     : https://prove2.me/theorems/5d4a01fd-2976-5b49-bfa2-452b05addebc
-- title:
--   Row Type Inv: ent B eq
-- statement:
--   The Row Type Inv construction uses the ent B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L164-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharMulInvEqOne.lean#L164-L168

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

theorem GlobalTheory.RowTypeInv.entB_eq (k₀ n : ℕ) (ex : ℕ → ℕ) (g : HomE E (n + 0) (n + 0)) (p p' : ℕ) (hp : p < n) (hp' : p' < n) :
    entB q k₀ 0 n 0 n ex ex g p p' = ent g p p' := by sorry
