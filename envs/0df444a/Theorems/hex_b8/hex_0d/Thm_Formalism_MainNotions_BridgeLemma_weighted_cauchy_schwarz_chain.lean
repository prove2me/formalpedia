-- Prove2me | Theorems.hex_b8.hex_0d.Thm_Formalism_MainNotions_BridgeLemma_weighted_cauchy_schwarz_chain
-- name    : Formalism.MainNotions.BridgeLemma.weighted_cauchy_schwarz_chain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:02:38.428885+00:00
-- url     : https://prove2.me/theorems/b80d1cec-6401-5c28-93e0-d141915dc403
-- title:
--   Bridge Lemma: weighted cauchy schwarz chain
-- statement:
--   The Bridge Lemma construction uses the weighted cauchy schwarz chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L269-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L269-L295

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open scoped ENNReal

theorem Formalism.MainNotions.BridgeLemma.weighted_cauchy_schwarz_chain {Cls Pt : Type} (wC : Cls → ℝ≥0∞) (t a : Cls → Pt → ℝ≥0∞) (nu J W M : Pt → ℝ≥0∞)
    (h0 : ∀ γ, W γ ≠ 0) (ht : ∀ γ, W γ ≠ ⊤)
    (h1 : ∀ c γ, t c γ ^ 2 ≤ nu γ * a c γ * J γ)
    (h2 : ∀ γ, nu γ * ∑' c, wC c * a c γ ≤ M γ) :
    ∑' c, wC c * (∑' γ, t c γ) ^ 2 ≤ (∑' γ, (W γ)⁻¹) * ∑' γ, W γ * M γ * J γ := by sorry
