-- Prove2me | Theorems.hex_aa.hex_48.Thm_GlobalTheory_LatChain_exists_mul_one_sub_smul
-- name    : GlobalTheory.LatChain.exists_mul_one_sub_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:12:18.161428+00:00
-- url     : https://prove2.me/theorems/aa480d70-1b44-5346-a3f3-ebba6946254b
-- title:
--   Lat Chain: exists mul one sub smul
-- statement:
--   The Lat Chain construction uses the exists mul one sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriangularModulusInverse.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriangularModulusInverse.lean#L13-L36

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_26.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusInverse
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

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
open GlobalTheory GlobalTheory.LatChain
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LatChain.exists_mul_one_sub_smul {R : Subring K} {h : K} (hh : Small R h) {F : Matrix (Fin N) (Fin N) K}
    (hF : F ∈ R.matrix) : ∃ G ∈ R.matrix, G * (1 - h • F) = 1 := by sorry
