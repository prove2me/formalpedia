-- Prove2me | Theorems.hex_70.hex_71.Thm_Formalism_L2_Col_ocbS_natCast_surj
-- name    : Formalism.L2.Col.ocbS_natCast_surj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:32:23.595378+00:00
-- url     : https://prove2.me/theorems/707129bf-6561-58df-b4c5-27170f4eb89c
-- title:
--   Col: ocb S nat Cast surj
-- statement:
--   The Col construction uses the ocb S nat Cast surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L37-L49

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

theorem Formalism.L2.Col.ocbS_natCast_surj (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hp : q.Prime) (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = q)
    (ρ : 𝓞 E ⧸ P.asIdeal) : ∃ ρ₀ : ℕ, ρ₀ < q ∧ ((ρ₀ : ℕ) : 𝓞 E ⧸ P.asIdeal) = ρ := by sorry
