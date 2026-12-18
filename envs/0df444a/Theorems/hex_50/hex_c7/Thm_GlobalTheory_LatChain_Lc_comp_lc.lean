-- Prove2me | Theorems.hex_50.hex_c7.Thm_GlobalTheory_LatChain_Lc_comp_lc
-- name    : GlobalTheory.LatChain.Lc.comp_lc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:01:52.727013+00:00
-- url     : https://prove2.me/theorems/50c7332f-bdea-5c81-9c77-c64cf5dadcfc
-- title:
--   Lc: comp lc
-- statement:
--   The Lc construction uses the comp lc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinkedOfGeneratorMultiplication.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinkedOfGeneratorMultiplication.lean#L18-L23

import Mathlib
import Definitions.hex_b1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularFrameDiagonalRatiosStatement
import Definitions.hex_53.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalGeneratorsCohereNearPointStatement
import Definitions.hex_9d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinkedOfGeneratorMultiplication
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {K : Type} [Field K] {R : Subring K} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem GlobalTheory.LatChain.Lc.comp_lc {f : σ → K} {g : τ → K} {a : K} (h : Lc R f a) (hf : ∀ s, Lc R g (f s)) : Lc R g a := by sorry
