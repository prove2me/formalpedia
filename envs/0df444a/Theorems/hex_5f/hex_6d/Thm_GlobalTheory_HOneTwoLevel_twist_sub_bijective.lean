-- Prove2me | Theorems.hex_5f.hex_6d.Thm_GlobalTheory_HOneTwoLevel_twist_sub_bijective
-- name    : GlobalTheory.HOneTwoLevel.twist_sub_bijective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:23:16.301007+00:00
-- url     : https://prove2.me/theorems/5f6df955-7ade-5161-b4e4-34af1736cb97
-- title:
--   HOne Two Level: twist sub bijective
-- statement:
--   The HOne Two Level construction uses the twist sub bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H1H2LocalDuality.lean#L128-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H1H2LocalDuality.lean#L128-L147

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_c6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCohomologyVanishesTameInertiaNoFixedStatement
import Definitions.hex_0a.hex_47.Def_Formalism_SharpRestriction_LevelLetterCocycles_CohomologyScalarsVanish_PfCohScalarsVanish
import Definitions.hex_2b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H1H2LocalDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HOneTwoLevel
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}

theorem GlobalTheory.HOneTwoLevel.twist_sub_bijective {k : Type} [Field k] {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (c : k) (hc : c ≠ 0)
    (hne : ¬ A.charpoly.IsRoot c) :
    Function.Bijective (fun v : Fin n → k => c⁻¹ • Matrix.toLin' A v - v) := by sorry
