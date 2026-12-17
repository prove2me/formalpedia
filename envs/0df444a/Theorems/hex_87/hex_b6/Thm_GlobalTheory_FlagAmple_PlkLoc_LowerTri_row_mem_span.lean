-- Prove2me | Theorems.hex_87.hex_b6.Thm_GlobalTheory_FlagAmple_PlkLoc_LowerTri_row_mem_span
-- name    : GlobalTheory.FlagAmple.PlkLoc.LowerTri.row_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:56:59.457604+00:00
-- url     : https://prove2.me/theorems/87b692e8-144b-55e3-9660-1809e439b027
-- title:
--   Lower Tri: row mem span
-- statement:
--   The Lower Tri construction uses the row mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerMatricesLowerTriangular.lean#L34-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerMatricesLowerTriangular.lean#L34-L74

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoordNeZero
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_7d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerMatricesLowerTriangular
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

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
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.PlkLoc GlobalTheory.FlagAmple.PlkLoc.LowerTri
open GlobalTheory.FlagEmb

theorem GlobalTheory.FlagAmple.PlkLoc.LowerTri.row_mem_span {K : Type} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) (hB : IsUnit B.det) (i : Fin n)
    (h : (i : ℕ) + 1 < n)
    (hp : ∃ r : Kˣ, plk (what₂ A ⟨(i : ℕ) + 1, h⟩) id = (r : K) • plk (what₂ B ⟨(i : ℕ) + 1, h⟩) id) :
    ∃ c : Fin n → K, (∀ l, i < l → c l = 0) ∧ A i = Matrix.vecMul c B := by sorry
