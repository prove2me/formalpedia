-- Prove2me | Theorems.hex_be.hex_77.Thm_GlobalTheory_FrobeniusCharacterNorms_rpow_exp_eq
-- name    : GlobalTheory.FrobeniusCharacterNorms.rpow_exp_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:03:33.972294+00:00
-- url     : https://prove2.me/theorems/be778f76-5b3c-5b38-9828-24722e6afef2
-- title:
--   Frobenius Character Norms: rpow exp eq
-- statement:
--   The Frobenius Character Norms construction uses the rpow exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthWeightStatement.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthWeightStatement.lean#L57-L60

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
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}

theorem GlobalTheory.FrobeniusCharacterNorms.rpow_exp_eq {q x y : ℝ} (hq : 1 < q) (h : q ^ x = q ^ y) : x = y := by sorry
