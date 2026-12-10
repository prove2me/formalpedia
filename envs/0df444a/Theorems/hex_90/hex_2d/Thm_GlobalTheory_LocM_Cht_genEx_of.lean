-- Prove2me | Theorems.hex_90.hex_2d.Thm_GlobalTheory_LocM_Cht_genEx_of
-- name    : GlobalTheory.LocM.Cht.genEx_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T12:02:15.42101+00:00
-- url     : https://prove2.me/theorems/902d65b4-ff4e-5b59-ba0d-e01aaab441aa
-- title:
--   Cht: gen Ex of
-- statement:
--   The Cht construction uses the gen Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankEqZeroIff.lean#L221-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankEqZeroIff.lean#L221-L266

import Mathlib
import Definitions.hex_ff.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemMaximalIdealBall
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ} {ct : At S κ p}
variable {Z : ct.Mdl} {y : DVP ct} {e : Ext y}

theorem GlobalTheory.LocM.Cht.genEx_of (h₁ : StalkSt) (h₂ : FieldSt) (h₃ : ExtendSt) (h₄ : FamSt) (ct : At S κ p) : GenEx ct := by sorry
