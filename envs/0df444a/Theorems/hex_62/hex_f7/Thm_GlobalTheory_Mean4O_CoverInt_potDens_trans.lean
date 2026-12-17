-- Prove2me | Theorems.hex_62.hex_f7.Thm_GlobalTheory_Mean4O_CoverInt_potDens_trans
-- name    : GlobalTheory.Mean4O.CoverInt.potDens_trans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:14:59.595651+00:00
-- url     : https://prove2.me/theorems/62f7606d-95c5-58d1-9e63-5b9fd795639d
-- title:
--   Cover Int: pot Dens trans
-- statement:
--   The Cover Int construction uses the pot Dens trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedChartHolomorphicCompat.lean#L62-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedChartHolomorphicCompat.lean#L62-L83

import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_fc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedChartHolomorphicCompat
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue GlobalTheory.Mean4O.CoverInt
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CoverInt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {e : ℕ} {M : Man e}

theorem GlobalTheory.Mean4O.CoverInt.potDens_trans (I : ManIs M Y) {a : Fin (M.n + 1)} {P : LocPot (M.X a)}
    (hP : IsPotential (M.A a) P) (c c' : AlgChart Y.str (I.ε a) e) {x : M.X a}
    (hx : x ∈ (tChart I c).source) (hx' : x ∈ (tChart I c').source) :
    potDens I P c x = ‖transDet (tChart I c) (tChart I c') x‖ ^ 2 * potDens I P c' x := by sorry
