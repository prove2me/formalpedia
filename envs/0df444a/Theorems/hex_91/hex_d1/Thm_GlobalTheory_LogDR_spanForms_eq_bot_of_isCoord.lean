-- Prove2me | Theorems.hex_91.hex_d1.Thm_GlobalTheory_LogDR_spanForms_eq_bot_of_isCoord
-- name    : GlobalTheory.LogDR.spanForms_eq_bot_of_isCoord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:23:38.153805+00:00
-- url     : https://prove2.me/theorems/91d1fe7f-7343-57b1-838c-cc0170c9730f
-- title:
--   Log DR: span Forms eq bot of is Coord
-- statement:
--   The Log DR construction uses the span Forms eq bot of is Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/SerreVanishingSncAtlas.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/SerreVanishingSncAtlas.lean#L27-L40

import Mathlib
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_cb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSubsingletonCohTwistTensLbPow
import Definitions.hex_b9.hex_d3.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CechLatticeCohomologyVanish
import Definitions.hex_f5.hex_fb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ExistsLatticeModel
import Definitions.hex_e3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLatModelTwist
import Definitions.hex_48.hex_c1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_LogFormsLatticeFiniteStatement
import Definitions.hex_0a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAtSmulMem
import Definitions.hex_03.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemSpanFormsOfMulMem
import Definitions.hex_42.hex_33.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_SerreVanishingSncAtlas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.LogDR GlobalTheory.LogPair
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory.Twist GlobalTheory.LB GlobalTheory.QCoh

theorem GlobalTheory.LogDR.spanForms_eq_bot_of_isCoord {K : Type} [Field K] {n : ℕ} {x : Fin n → Kˣ} (hx : IsCoord x)
    (M : Set K) (H : Set Ω[K⁄ℤ]) {a : ℕ} (ha : n < a) : spanForms M H a = ⊥ := by sorry
