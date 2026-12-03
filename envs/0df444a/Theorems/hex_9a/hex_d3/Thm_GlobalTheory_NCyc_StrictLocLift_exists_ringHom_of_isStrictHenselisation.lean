-- Prove2me | Theorems.hex_9a.hex_d3.Thm_GlobalTheory_NCyc_StrictLocLift_exists_ringHom_of_isStrictHenselisation
-- name    : GlobalTheory.NCyc.StrictLocLift.exists_ringHom_of_isStrictHenselisation
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:30:08.833357+00:00
-- url     : https://prove2.me/theorems/9ad341f7-3d89-5496-a01e-9107bef21e05
-- title:
--   Strict Loc Lift: exists ring Hom of is Strict Henselisation
-- statement:
--   The Strict Loc Lift construction uses the exists ring Hom of is Strict Henselisation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRingHomOfIsStrictHenselisation.lean#L82-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRingHomOfIsStrictHenselisation.lean#L82-L95

import Mathlib
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselian
import Definitions.hex_13.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatMapMaximalIdealIsSeparable
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomOfIsStrictHenselisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.NCyc GlobalTheory.NCyc.StrictLocLift

theorem GlobalTheory.NCyc.StrictLocLift.exists_ringHom_of_isStrictHenselisation {R S T : Type} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] [CommRing T] [HenselianLocalRing T] [IsSepClosed (ResidueField T)]
    (a : R →+* S) (ha : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsStrictHenselisation a) (b : R →+* T) [IsLocalHom b] :
    ∃ g : S →+* T, g.comp a = b := by sorry
