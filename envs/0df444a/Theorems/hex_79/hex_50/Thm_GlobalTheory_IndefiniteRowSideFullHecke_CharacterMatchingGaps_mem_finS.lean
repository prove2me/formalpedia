-- Prove2me | Theorems.hex_79.hex_50.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterMatchingGaps_mem_finS
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.mem_finS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:03:42.260714+00:00
-- url     : https://prove2.me/theorems/79504159-8c3b-5900-aebb-2ba3b215e540
-- title:
--   Character Matching Gaps: mem fin S
-- statement:
--   The Character Matching Gaps construction uses the mem fin S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/CharacterPartsGaps.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/CharacterPartsGaps.lean#L57-L62

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_af.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CharacterPartsGaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps

theorem GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps.mem_finS (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    v ∈ finS D ↔ ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal := by sorry
