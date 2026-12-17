-- Prove2me | Theorems.hex_b9.hex_f1.Thm_GlobalTheory_LatChain_smul_mem_matrix
-- name    : GlobalTheory.LatChain.smul_mem_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:12:47.558264+00:00
-- url     : https://prove2.me/theorems/b9f161da-33fe-5d44-8d67-bbfaaeb05332
-- title:
--   Lat Chain: smul mem matrix
-- statement:
--   The Lat Chain construction uses the smul mem matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriangularModulusProducts.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriangularModulusProducts.lean#L27-L28

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_16.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusProducts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatChain
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LatChain.smul_mem_matrix {R : Subring K} {c : K} {M : Matrix (Fin N) (Fin N) K} (hc : c ∈ R) (hM : M ∈ R.matrix) :
    c • M ∈ R.matrix := by sorry
