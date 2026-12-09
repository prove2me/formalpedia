-- Prove2me | Theorems.hex_b8.hex_11.Thm_GlobalTheory_IntFam_TermLift_gB_trT
-- name    : GlobalTheory.IntFam.TermLift.gB_trT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:31:34.05551+00:00
-- url     : https://prove2.me/theorems/b8115313-8b1a-587f-8ee0-0917822b4fa7
-- title:
--   Term Lift: g B tr T
-- statement:
--   The Term Lift construction uses the g B tr T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeneratorCorrespondencePullback.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeneratorCorrespondencePullback.lean#L36-L41

import Mathlib
import Definitions.hex_d1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralCharts
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratorCorrespondencePullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.UU Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IntFam
noncomputable section
open GlobalTheory GlobalTheory.IntFam GlobalTheory.IntFam.TermLift
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)

theorem GlobalTheory.IntFam.TermLift.gB_trT (mu : D.X) : gB D ≫ trT D (toUnit (𝟙_ _) ≫ D.c mu) = trB D mu ≫ gB D := by sorry
