-- Prove2me | Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
-- name    : GlobalTheory.FlagEmb.LeftInv.map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:24:21.773198+00:00
-- url     : https://prove2.me/theorems/d08386c3-0ccf-5630-8137-cd18c28dbc9c
-- title:
--   Left Inv: map
-- statement:
--   The Left Inv construction uses the map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsFrameCover.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsFrameCover.lean#L93-L98

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.FlagEmb
variable {T : Type} (m : T → ℕ)
variable {m} {S : Type} [CommRing S] {M : ℕ}

theorem GlobalTheory.FlagEmb.LeftInv.map {ι : Type} {S' : Type} [CommRing S'] (φ : S →+* S') {D c : ι → Fin M → S} (h : LeftInv D c) :
    LeftInv (fun z => φ ∘ D z) (fun z => φ ∘ c z) := by sorry
