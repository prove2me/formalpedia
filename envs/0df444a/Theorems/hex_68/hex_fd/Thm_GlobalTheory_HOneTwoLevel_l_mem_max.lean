-- Prove2me | Theorems.hex_68.hex_fd.Thm_GlobalTheory_HOneTwoLevel_l_mem_max
-- name    : GlobalTheory.HOneTwoLevel.l_mem_max
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:16:35.184963+00:00
-- url     : https://prove2.me/theorems/68fd4217-6b67-5ec2-b822-5f2d6047c66d
-- title:
--   HOne Two Level: l mem max
-- statement:
--   The HOne Two Level construction uses the l mem max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H1H2LocalDuality.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H1H2LocalDuality.lean#L15-L35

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

theorem GlobalTheory.HOneTwoLevel.l_mem_max (N : NData R H what₂) (i : N.Loc) :
    ((N.l i : ℕ) : N.O i) ∈ IsLocalRing.maximalIdeal (N.O i) := by sorry
