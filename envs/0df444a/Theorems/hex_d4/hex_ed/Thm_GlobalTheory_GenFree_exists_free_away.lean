-- Prove2me | Theorems.hex_d4.hex_ed.Thm_GlobalTheory_GenFree_exists_free_away
-- name    : GlobalTheory.GenFree.exists_free_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:02:25.922496+00:00
-- url     : https://prove2.me/theorems/d4ed37d1-5069-59c0-a484-08cb6ebc9c69
-- title:
--   Gen Free: exists free away
-- statement:
--   The Gen Free construction uses the exists free away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineFiniteFree.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineFiniteFree.lean#L12-L17

import Mathlib
import Definitions.hex_be.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLink
import Definitions.hex_4c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeGenericNeZeroEquidimensional
import Definitions.hex_f3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineFiniteFree
import Theorems.hex_b7.hex_af.Thm_GlobalTheory_exists_free_away

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.GenDeg
open GlobalTheory GlobalTheory.GenFree

theorem GlobalTheory.GenFree.exists_free_away (A M : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] : ∃ g : A, g ≠ 0 ∧ Module.Free (Localization.Away g) (LocalizedModule.Away g M) := by sorry
