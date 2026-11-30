-- Prove2me | Theorems.hex_b8.hex_3d.Thm_GlobalTheory_FrobeniusCharacterNorms_sixth_weight_purity
-- name    : GlobalTheory.FrobeniusCharacterNorms.sixth_weight_purity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:17:34.273403+00:00
-- url     : https://prove2.me/theorems/b83d584e-b5c9-57ec-884e-d5971c6f039e
-- title:
--   Frobenius Character Norms: sixth weight purity
-- statement:
--   The Frobenius Character Norms construction uses the sixth weight purity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthWeightStatement.lean#L68-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthWeightStatement.lean#L68-L135

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_13.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedFrobeniusEigenUnit
import Definitions.hex_d5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthWeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobeniusCharacterNorms
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition

theorem GlobalTheory.FrobeniusCharacterNorms.sixth_weight_purity : PurityStringWeight := by sorry
