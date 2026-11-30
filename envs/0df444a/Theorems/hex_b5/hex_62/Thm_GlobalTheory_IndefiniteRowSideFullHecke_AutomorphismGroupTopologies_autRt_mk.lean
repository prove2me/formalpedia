-- Prove2me | Theorems.hex_b5.hex_62.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AutomorphismGroupTopologies_autRt_mk
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies.autRt_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:23:51.028959+00:00
-- url     : https://prove2.me/theorems/b5624b02-45d5-45ce-9bf2-88252f2fa2a7
-- title:
--   Automorphism Group Topologies: aut Rt mk
-- statement:
--   The Automorphism Group Topologies construction uses the aut Rt mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/CuspFormLaws.lean#L54-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/CuspFormLaws.lean#L54-L54

import Mathlib
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ConjugateFieldNorm
import Definitions.hex_b6.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CuspFormLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm
open scoped TensorProduct
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E] {r : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies.autRt_mk (V : HSpace E r) (h g : GA F V) : autRt F V h (autMk F V g) = autMk F V (g * h) := by sorry
