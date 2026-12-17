-- Prove2me | Theorems.hex_4f.hex_c2.Thm_GlobalTheory_Mean4O_CoverInt_tChart_apply
-- name    : GlobalTheory.Mean4O.CoverInt.tChart_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:47:19.721498+00:00
-- url     : https://prove2.me/theorems/4fc2eaff-3f05-5144-939b-0a58dfb007e7
-- title:
--   Cover Int: t Chart apply
-- statement:
--   The Cover Int construction uses the t Chart apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemTChartSource.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemTChartSource.lean#L25-L26

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CoverInt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {e : ℕ} {M : Man e}

theorem GlobalTheory.Mean4O.CoverInt.tChart_apply (I : ManIs M Y) {a : Fin (M.n + 1)} (c : AlgChart Y.str (I.ε a) e) (x : M.X a) :
    tChart I c x = c.e (I.pt a x) := by sorry
