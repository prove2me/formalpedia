-- Prove2me | Theorems.hex_56.hex_14.Thm_GlobalTheory_NefSectionGrowth_isProjOver_strHom
-- name    : GlobalTheory.NefSectionGrowth.isProjOver_strHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:27:39.867381+00:00
-- url     : https://prove2.me/theorems/561421ae-da42-537e-bc09-0beb1b1220f0
-- title:
--   Nef Section Growth: is Proj Over str Hom
-- statement:
--   The Nef Section Growth construction uses the is Proj Over str Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefSectionGrowthLeIntersection.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefSectionGrowthLeIntersection.lean#L14-L16

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_f7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefSectionGrowthLeIntersection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NefSectionGrowth

theorem GlobalTheory.NefSectionGrowth.isProjOver_strHom {F : Type} [Field F] (Y : Var F) : IsProjOver (strHom F Y.X) := by sorry
