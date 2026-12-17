-- Prove2me | Theorems.hex_c2.hex_42.Thm_GlobalTheory_LatChain_lc_gens_of_triMod
-- name    : GlobalTheory.LatChain.lc_gens_of_triMod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:16:25.373577+00:00
-- url     : https://prove2.me/theorems/c2420f97-fee6-532b-931f-fd847b34cab0
-- title:
--   Lat Chain: lc gens of tri Mod
-- statement:
--   The Lat Chain construction uses the lc gens of tri Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TridiagonalModuleLocalGenerators.lean#L10-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TridiagonalModuleLocalGenerators.lean#L10-L62

import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_2a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TridiagonalModuleLocalGenerators
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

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

theorem GlobalTheory.LatChain.lc_gens_of_triMod : ∀ (K : Type) [Field K] (N : ℕ) (R : Subring K) (γ b : K) (A : Matrix (Fin N) (Fin N) K)
    (d y : Fin N → K), γ ∈ R → b ∈ R → A ∈ R.matrix → (∀ l, y l ∈ R) → TriMod R (γ * b) A d →
    (∀ i : Fin N, d i ∈ R ∧ Lc R (gens γ y i.succ) ((A.mulVec y) i - d i * y i)) ∧
      ∀ i s, Lc R (gens γ y i) (gens γ (A.mulVec y) i s) := by sorry
