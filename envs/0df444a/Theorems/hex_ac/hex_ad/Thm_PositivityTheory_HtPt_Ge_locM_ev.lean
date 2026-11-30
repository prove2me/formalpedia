-- Prove2me | Theorems.hex_ac.hex_ad.Thm_PositivityTheory_HtPt_Ge_locM_ev
-- name    : PositivityTheory.HtPt.Ge.locM_ev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:48:22.86227+00:00
-- url     : https://prove2.me/theorems/acad593d-f99f-5beb-a4a9-bb0d4f94342f
-- title:
--   Ge: loc M ev
-- statement:
--   The Ge construction uses the loc M ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoefMemDual.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CoefMemDual.lean#L63-L69

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_c4.hex_bf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeFrame
import Definitions.hex_9b.hex_25.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaGram
import Definitions.hex_7f.hex_b5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FinitelyGeneratedHomology
import Definitions.hex_93.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoefMemDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct Filter
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {B : Subalgebra o Ω} {u : Ω} {hu : u ∈ B}
variable {V : Type} [AddCommGroup V] [Module Ω V]

theorem PositivityTheory.HtPt.Ge.locM_ev {M : Submodule B V} {v : V} (h : v ∈ locM M u hu) : ∀ᶠ n in atTop, u ^ n • v ∈ M := by sorry
