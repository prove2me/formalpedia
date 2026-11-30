-- Prove2me | Theorems.hex_c4.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TrivialOfDensityOneCharacters_valueOneAt_of_trivAt
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TrivialOfDensityOneCharacters.valueOneAt_of_trivAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:02:08.64297+00:00
-- url     : https://prove2.me/theorems/c44c7b3d-966b-591f-92b7-232dd35901be
-- title:
--   Trivial Of Density One Characters: value One At of triv At
-- statement:
--   The Trivial Of Density One Characters construction uses the value One At of triv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/TrivialOfDensityOne.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/TrivialOfDensityOne.lean#L27-L28

import Mathlib
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TrivialOfDensityOneCharacters
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.IndefiniteRowSideFullHecke.TrivialOfDensityOneCharacters.valueOneAt_of_trivAt {χ : Ideles L →* ℂˣ} {P : HeightOneSpectrum (𝓞 L)} (h : TrivAt χ P) :
    ValueOneAt χ P := by sorry
