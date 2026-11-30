-- Prove2me | Theorems.hex_ab.hex_5c.Thm_UpperTheory_Esk_pf_Fsum
-- name    : UpperTheory.Esk.pf_Fsum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:49.171345+00:00
-- url     : https://prove2.me/theorems/ab5ca990-ae8b-4320-b777-cc5f2aec198a
-- title:
--   Esk: pf Fsum
-- statement:
--   The Esk construction uses the pf Fsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFsum.lean#L36-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFsum.lean#L36-L91

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_7b.hex_ce.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFsum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open UpperTheory.Esk.SummedOrbitIntegrals

theorem UpperTheory.Esk.pf_Fsum : UpperTheory.Esk.E0a → UpperTheory.Esk.Fsum := by sorry
