-- Prove2me | Theorems.hex_6c.hex_ab.Thm_GlobalTheory_ThK_Dbl_Inert_prod_fold
-- name    : GlobalTheory.ThK.Dbl.Inert.prod_fold
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:41:45.27182+00:00
-- url     : https://prove2.me/theorems/6cab95ef-9b9a-5279-83bc-42406762f993
-- title:
--   Inert: prod fold
-- statement:
--   The Inert construction uses the prod fold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocUnrInertN.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocUnrInertN.lean#L9-L18

import Definitions.hex_86.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_UnramDoublingInert
import Definitions.hex_3b.hex_1a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInertN
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Inert
open MeasureTheory Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables

theorem GlobalTheory.ThK.Dbl.Inert.prod_fold (T : ℕ → ℂ) (n : ℕ) :
    (∏ i : Fin (n / 2), T (n - 1 - i) * T i) * (if Odd n then T (n / 2) else 1) = ∏ k ∈ Finset.range n, T k := by sorry
