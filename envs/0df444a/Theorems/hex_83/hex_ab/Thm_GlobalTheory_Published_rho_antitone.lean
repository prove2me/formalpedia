-- Prove2me | Theorems.hex_83.hex_ab.Thm_GlobalTheory_Published_rho_antitone
-- name    : GlobalTheory.Published.rho_antitone
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:25:21.298734+00:00
-- url     : https://prove2.me/theorems/83abcaef-899f-5c40-a9ab-144432ed1974
-- title:
--   Published: rho antitone
-- statement:
--   The Published construction uses the rho antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DiscreteSeriesUpqExistsIffDsExists.lean#L28-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DiscreteSeriesUpqExistsIffDsExists.lean#L28-L54

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.rho_antitone {N : ℕ} (ε : Fin N → Bool) : Antitone (rhoC ε + rhoN ε) := by sorry
