-- Prove2me | Theorems.hex_9b.hex_62.Thm_P2M_PositivityTheory_AutomorphicGaloisHodgeTate_G8_occMove__C_alg_643cb884e768
-- name    : P2M_PositivityTheory_AutomorphicGaloisHodgeTate_G8_occMove__C_alg_643cb884e768
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:55:30.531375+00:00
-- url     : https://prove2.me/theorems/9b622589-fa03-543a-bc0a-57fe162cc8d6
-- title:
--   P2 M Positivity Theory Automorphic Galois Hodge Tate G8 occ Move  C alg 643cb884e768: P2 M Positivity Theory Automorphic Galois Hodge Tate G8 occ Move  C alg 643cb884e768
-- statement:
--   The P2 M Positivity Theory Automorphic Galois Hodge Tate G8 occ Move  C alg 643cb884e768 construction uses the P2 M Positivity Theory Automorphic Galois Hodge Tate G8 occ Move  C alg 643cb884e768 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/OccMoveHolds.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/OccMoveHolds.lean#L15-L17

import Definitions.hex_64.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpStepOf
import Definitions.hex_cb.hex_17.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_MemRangeOfSol
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f1.hex_a5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_OccMoveHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalV GlobalTheory.HTLink GlobalTheory.HodgeCoh GlobalTheory.EtC GlobalTheory.Pst
open UpperTheory.Gal.Int.Geo GlobalTheory.WeilDeligne GlobalTheory.HeckeGal
open Matrix
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8

theorem P2M_PositivityTheory_AutomorphicGaloisHodgeTate_G8_occMove__C_alg_643cb884e768 {l : ℕ} [Fact l.Prime] (g : GQ l) (x : Qbar l) :
    Formalism.Per.σC g (algebraMap (Qbar l) ℂ_[l] x) = algebraMap (Qbar l) ℂ_[l] (g x) := by sorry

alias «PositivityTheory».«AutomorphicGaloisHodgeTate».«G8».«occMove_σC_alg» := P2M_PositivityTheory_AutomorphicGaloisHodgeTate_G8_occMove__C_alg_643cb884e768
