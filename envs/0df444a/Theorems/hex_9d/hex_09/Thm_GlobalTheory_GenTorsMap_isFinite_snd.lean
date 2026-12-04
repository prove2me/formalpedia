-- Prove2me | Theorems.hex_9d.hex_09.Thm_GlobalTheory_GenTorsMap_isFinite_snd
-- name    : GlobalTheory.GenTorsMap.isFinite_snd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:44:51.196796+00:00
-- url     : https://prove2.me/theorems/9d09f4df-8440-5601-8279-aec7effaf95c
-- title:
--   Gen Tors Map: is Finite snd
-- statement:
--   The Gen Tors Map construction uses the is Finite snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/GenericPartImagePullback.lean#L114-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/GenericPartImagePullback.lean#L114-L136

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_95.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHomOfEquivariant
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_cb.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsUniquePairIff
import Definitions.hex_aa.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartImagePullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GenTorsMap
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.GenTorsMap.isFinite_snd {W : (Sp R).Opens} (hW : (W : Set (Sp R)).Nonempty) (N : Over W.toScheme)
    (hN : IsFinite N.hom) : IsFinite (pullback.snd (overW W N).hom (jK R)) := by sorry
