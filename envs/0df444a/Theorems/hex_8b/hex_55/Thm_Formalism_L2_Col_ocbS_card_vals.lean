-- Prove2me | Theorems.hex_8b.hex_55.Thm_Formalism_L2_Col_ocbS_card_vals
-- name    : Formalism.L2.Col.ocbS_card_vals
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:33:19.663658+00:00
-- url     : https://prove2.me/theorems/8b55074b-6de2-5eb4-9575-60eeb09d2498
-- title:
--   Col: ocb S card vals
-- statement:
--   The Col construction uses the ocb S card vals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L134-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L134-L180

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
open Classical

theorem Formalism.L2.Col.ocbS_card_vals (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (hp : q.Prime)
    (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = q) {A B d : ℕ} (hd : d ≤ A) (hB : 1 ≤ B) (ρ : 𝓞 E ⧸ P.asIdeal) :
    ((LocE.valsQ E q A B).filter (fun v => IntAt P ((q : E) ^ d * v) ∧ redP P ((q : E) ^ d * v) = ρ)).card = q ^ (B + d - 1) := by sorry
