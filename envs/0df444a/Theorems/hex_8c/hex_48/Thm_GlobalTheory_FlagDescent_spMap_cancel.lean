-- Prove2me | Theorems.hex_8c.hex_48.Thm_GlobalTheory_FlagDescent_spMap_cancel
-- name    : GlobalTheory.FlagDescent.spMap_cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:25:39.437056+00:00
-- url     : https://prove2.me/theorems/8c4887ce-9399-56c6-9343-58a75666d3d8
-- title:
--   Flag Descent: sp Map cancel
-- statement:
--   The Flag Descent construction uses the sp Map cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPointNumberFieldModel.lean#L89-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPointNumberFieldModel.lean#L89-L98

import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_fd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointNumberFieldModel
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_ArcPoint_spMap_cancel
import Theorems.hex_22.hex_f3.Thm_GlobalTheory_ConjSplit_spMap_cancel
import Theorems.hex_96.hex_2e.Thm_GlobalTheory_SS_ModelPoints_spMap_cancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ShFam.Pad AlgebraicGeometry CategoryTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagDescent
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal CategoryTheory.Limits

theorem GlobalTheory.FlagDescent.spMap_cancel {A Q B : Type} [CommRing A] [CommRing Q] [CommRing B] (ι : A →+* Q)
    (hι : Function.Injective ι) (f g : Sp A ⟶ Sp B) (h : spMap ι ≫ f = spMap ι ≫ g) : f = g := by sorry
