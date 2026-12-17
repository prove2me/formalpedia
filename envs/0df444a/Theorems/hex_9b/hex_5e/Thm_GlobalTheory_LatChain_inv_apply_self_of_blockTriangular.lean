-- Prove2me | Theorems.hex_9b.hex_5e.Thm_GlobalTheory_LatChain_inv_apply_self_of_blockTriangular
-- name    : GlobalTheory.LatChain.inv_apply_self_of_blockTriangular
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:59:37.161011+00:00
-- url     : https://prove2.me/theorems/9b5ee7fc-0582-5464-a8c7-936285838dc5
-- title:
--   Lat Chain: inv apply self of block Triangular
-- statement:
--   The Lat Chain construction uses the inv apply self of block Triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTransitionMatrixOfGenerators.lean#L58-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTransitionMatrixOfGenerators.lean#L58-L70

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_b1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularFrameDiagonalRatiosStatement
import Definitions.hex_32.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusProductsStatement
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransitionMatrixOfGenerators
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.LatChain
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LatChain.inv_apply_self_of_blockTriangular {B : Matrix (Fin N) (Fin N) K} (hB : B.BlockTriangular id)
    (hd : B.det ≠ 0) (i : Fin N) : B⁻¹ i i = (B i i)⁻¹ := by sorry
