-- Prove2me | Theorems.hex_99.hex_93.Thm_GlobalTheory_T_rationalForm_eq_sum_localisation_projections
-- name    : GlobalTheory.T.rationalForm_eq_sum_localisation_projections
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:21.672859+00:00
-- url     : https://prove2.me/theorems/9993b518-9ee2-5f77-9c29-8c695703a478
-- title:
--   T: rational Form eq sum localisation projections
-- statement:
--   The T construction uses the rational Form eq sum localisation projections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalFormEqSumLocalisationProjectionsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalFormEqSumLocalisationProjectionsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalFormEqSumLocalisationProjections
import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalFormEqSumLocalisationProjectionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rationalForm_eq_sum_localisation_projections : ∀ (D : D7) (M : MtFam D) (T : NormalizedLocalCompatibility D M) (j : ℕ) (w : D.what₂.places.Pl), 1 ≤ j → j ≤ D.R.m → D.what₂.muAt w ≠ D.what₂.mu0 → HeckeStdTw T.B → ∀ y : D.what₂.MtL (D.what₂.muTw w) j, T.B.iV j w y = ∑ i ∈ (D.nd.locs j w).attach, T.Psi j w i.1 i.2 (D.nd.prMt i.1 (castMtInv D i.2 y)) := by sorry
