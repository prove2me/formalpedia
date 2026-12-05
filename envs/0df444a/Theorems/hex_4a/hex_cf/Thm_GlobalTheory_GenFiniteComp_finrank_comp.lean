-- Prove2me | Theorems.hex_4a.hex_cf.Thm_GlobalTheory_GenFiniteComp_finrank_comp
-- name    : GlobalTheory.GenFiniteComp.finrank_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:09:27.952396+00:00
-- url     : https://prove2.me/theorems/4acf26af-86be-530c-8c8c-c0cf3d9118c1
-- title:
--   Gen Finite Comp: finrank comp
-- statement:
--   The Gen Finite Comp construction uses the finrank comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenFiniteCompDegreeMul.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenFiniteCompDegreeMul.lean#L28-L38

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GenFiniteComp

theorem GlobalTheory.GenFiniteComp.finrank_comp {A B C : CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ C) (hA : IsField A)
    (hB : IsField B) :
    (letI := (f ≫ g).hom.toAlgebra; Module.finrank A C) =
      (letI := f.hom.toAlgebra; Module.finrank A B) * (letI := g.hom.toAlgebra; Module.finrank B C) := by sorry
