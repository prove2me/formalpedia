-- Prove2me | Theorems.hex_c2.hex_41.Thm_GlobalTheory_CharVal_val_smul_le
-- name    : GlobalTheory.CharVal.val_smul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:12.039401+00:00
-- url     : https://prove2.me/theorems/c241f7f3-ad38-5bab-a61d-e90995a1893b
-- title:
--   Char Val: val smul le
-- statement:
--   The Char Val construction uses the val smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MaxVSpanSingleton.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MaxVSpanSingleton.lean#L32-L34

import Mathlib
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CharVal
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}

theorem GlobalTheory.CharVal.val_smul_le (r : 𝓞 E) (a : E) : P.valuation E (r • a) ≤ P.valuation E a := by sorry
