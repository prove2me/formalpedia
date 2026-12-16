-- Prove2me | Theorems.hex_72.hex_00.Thm_GlobalTheory_ShFam_HorIso_eq_zero_of_trace
-- name    : GlobalTheory.ShFam.HorIso.eq_zero_of_trace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:32:58.24815+00:00
-- url     : https://prove2.me/theorems/7200b7d0-aab2-593c-b81d-ad43470bbaeb
-- title:
--   Hor Iso: eq zero of trace
-- statement:
--   The Hor Iso construction uses the eq zero of trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalCoordinateLatticeIsometryDetOne.lean#L145-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HorizontalCoordinateLatticeIsometryDetOne.lean#L145-L150

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RelabBijective
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Theorems.hex_d5.hex_35.Thm_GlobalTheory_FrameFibre_eq_zero_of_trace
import Theorems.hex_ea.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_eq_zero_of_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.HorIso
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.ShFam.HorIso.eq_zero_of_trace (z : E) (h : ∀ a : 𝓞 E, Algebra.trace ℚ E ((a : E) * z) = 0) : z = 0 := by sorry
