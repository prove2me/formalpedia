-- Prove2me | Theorems.hex_78.hex_ee.Thm_GlobalTheory_FlagAmple_PlkVal_prod_castLE
-- name    : GlobalTheory.FlagAmple.PlkVal.prod_castLE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:51:20.237164+00:00
-- url     : https://prove2.me/theorems/78ee4ecb-227d-5965-896f-18e36358ab3a
-- title:
--   Plk Val: prod cast LE
-- statement:
--   The Plk Val construction uses the prod cast LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerRegularImpliesGeneration.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerRegularImpliesGeneration.lean#L70-L78

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoordNeZero
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_fa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerRegularImpliesGeneration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.PlkVal
open GlobalTheory.FlagAmple.PlkLoc GlobalTheory.ProjSpace GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.FlagBundle GlobalTheory.FlagEmb GlobalTheory.QCoh.Qcqs

theorem GlobalTheory.FlagAmple.PlkVal.prod_castLE {M : Type} [CommMonoid M] {n i : ℕ} (h : i ≤ n) (f : Fin n → M) :
    ∏ a : Fin i, f (Fin.castLE h a) = ∏ a : Fin n, if (a : ℕ) < i then f a else 1 := by sorry
