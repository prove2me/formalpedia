-- Prove2me | Theorems.hex_65.hex_e6.Thm_GlobalTheory_FrameCompare_mk_X
-- name    : GlobalTheory.FrameCompare.mk_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:18:59.520831+00:00
-- url     : https://prove2.me/theorems/65e6fbc0-8072-4ca5-b432-9e4bfdbb8019
-- title:
--   Frame Compare: mk X
-- statement:
--   The Frame Compare construction uses the mk X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/SecondCubicalLawIffClause.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/SecondCubicalLawIffClause.lean#L109-L110

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
open MvPolynomial (X)
variable {S : Type} [CommRing S] {d : ℕ}
attribute [local semireducible] castGen

theorem GlobalTheory.FrameCompare.mk_X {n : ℕ} (m : ℕ) (k : Fin n) (i : Fin d) :
    (Ideal.Quotient.mk _ (X (k, i)) : Jet S (Fin n × Fin d) m) = psJet m (pt S d k i) := by sorry
