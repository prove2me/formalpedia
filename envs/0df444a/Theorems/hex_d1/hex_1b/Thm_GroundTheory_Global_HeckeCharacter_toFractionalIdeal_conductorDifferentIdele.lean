-- Prove2me | Theorems.hex_d1.hex_1b.Thm_GroundTheory_Global_HeckeCharacter_toFractionalIdeal_conductorDifferentIdele
-- name    : GroundTheory.Global.HeckeCharacter.toFractionalIdeal_conductorDifferentIdele
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:51:53.086971+00:00
-- url     : https://prove2.me/theorems/d11bf876-310e-55f3-90ea-b585bf1c0e33
-- title:
--   Hecke Character: to Fractional Ideal conductor Different Idele
-- statement:
--   The Hecke Character construction uses the to Fractional Ideal conductor Different Idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremFE.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremFE.lean#L44-L47

import Mathlib
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Theorems.hex_b3.hex_42.Thm_GroundTheory_Global_IdeleGroup_conductor_ne_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.toFractionalIdeal_conductorDifferentIdele :
    toFractionalIdeal (ofFinite χ.conductorDifferentIdele) =
      idealUnit χ.conductor χ.conductor_ne_bot * differentUnit := by sorry
