-- Prove2me | Theorems.hex_5c.hex_25.Thm_GlobalTheory_LatChain_det_mem_of_mem_matrix
-- name    : GlobalTheory.LatChain.det_mem_of_mem_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:12:15.683805+00:00
-- url     : https://prove2.me/theorems/5c251727-a41c-52d5-8790-32f0d03b1713
-- title:
--   Lat Chain: det mem of mem matrix
-- statement:
--   The Lat Chain construction uses the det mem of mem matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriangularFrameDiagonalRatios.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriangularFrameDiagonalRatios.lean#L12-L16

import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_d3.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularFrameDiagonalRatios
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory GlobalTheory.LatChain
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LatChain.det_mem_of_mem_matrix {R : Subring K} {A : Matrix (Fin N) (Fin N) K} (h : A ∈ R.matrix) : A.det ∈ R := by sorry
