-- Prove2me | Theorems.hex_d4.hex_7a.Thm_Formalism_L2_Col_ocbS_card_res
-- name    : Formalism.L2.Col.ocbS_card_res
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:32:55.674816+00:00
-- url     : https://prove2.me/theorems/d47a6ca9-cd0c-5597-a4e2-3e303c974071
-- title:
--   Col: ocb S card res
-- statement:
--   The Col construction uses the ocb S card res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L97-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L97-L130

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem Formalism.L2.Col.ocbS_card_res (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hp : q.Prime) (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = q) {M : ℕ}
    (hM : 1 ≤ M) (ρ : 𝓞 E ⧸ P.asIdeal) :
    ((Finset.range (q ^ M)).filter (fun i => ((i : ℕ) : 𝓞 E ⧸ P.asIdeal) = ρ)).card = q ^ (M - 1) := by sorry
