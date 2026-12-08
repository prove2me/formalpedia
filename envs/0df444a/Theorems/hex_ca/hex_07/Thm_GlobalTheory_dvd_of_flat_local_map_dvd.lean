-- Prove2me | Theorems.hex_ca.hex_07.Thm_GlobalTheory_dvd_of_flat_local_map_dvd
-- name    : GlobalTheory.dvd_of_flat_local_map_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T07:18:53.194277+00:00
-- url     : https://prove2.me/theorems/ca074e82-b83d-5f1c-8748-6ae701003db5
-- title:
--   Global Theory: dvd of flat local map dvd
-- statement:
--   The Global Theory construction uses the dvd of flat local map dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MorphismExtensionFromGenericPoint.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MorphismExtensionFromGenericPoint.lean#L9-L19

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecMapFromSpecOfRangeSubset
import Definitions.hex_ee.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MorphismExtensionFromGenericPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory

theorem GlobalTheory.dvd_of_flat_local_map_dvd {A R : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R]
    (φ : A →+* R) (hf : φ.Flat) [hl : IsLocalHom φ] {a s : A} (h : φ s ∣ φ a) : s ∣ a := by sorry
