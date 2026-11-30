-- Prove2me | Theorems.hex_71.hex_69.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_exists_irreducible_big
-- name    : Formalism.RepresentationBoundsCohomology.ringDataObjects.exists_irreducible_big
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:18:18.796794+00:00
-- url     : https://prove2.me/theorems/7169e5e7-a741-4b10-881c-7f751918545c
-- title:
--   ring Data Objects: exists irreducible big
-- statement:
--   The ring Data Objects construction uses the exists irreducible big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/BigRes.lean#L12-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/BigRes.lean#L12-L45

import Definitions.hex_d2.hex_fb.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_LemmaFiveThreeAnyResidueField
import Definitions.hex_34.hex_ce.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_SplitExt
import Definitions.hex_ac.hex_09.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_BigRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical Polynomial
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG

theorem Formalism.RepresentationBoundsCohomology.ringDataObjects.exists_irreducible_big (k : Type) [Field k] [Finite k] (N : ℕ) :
    ∃ f : k[X], f.Monic ∧ Irreducible f ∧ (N : Cardinal) < Cardinal.mk (AdjoinRoot f) := by sorry
