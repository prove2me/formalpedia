-- Prove2me | Theorems.hex_a7.hex_dc.Thm_GlobalTheory_EigArith_supN_block
-- name    : GlobalTheory.EigArith.supN_block
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:05:14.187025+00:00
-- url     : https://prove2.me/theorems/a7dcfeb3-2c1c-5e92-a704-2797682d00ac
-- title:
--   Eig Arith: sup N block
-- statement:
--   The Eig Arith construction uses the sup N block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L216-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean#L216-L233

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrimeStatement
import Definitions.hex_d1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecompositionStatement
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletionStatement
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBoundStatement
import Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasis
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigArith
open Matrix
variable {K : Type} [Field K] {w : AbsoluteValue K ℝ}

theorem GlobalTheory.EigArith.supN_block (hw : IsNonarchimedean w) {N : ℕ} {ι : Type} (b : Fin N → ι) {U L : Matrix (Fin N) (Fin N) K}
    (hU : ∀ i j, w (U i j) ≤ 1) (hL : ∀ i j, w (L i j) ≤ 1)
    (hLU : ∀ r s, b r = b s → (L * U) r s = if r = s then 1 else 0) (τ : ι) (y : Fin N → K)
    (hy : ∀ r, b r ≠ τ → y r = 0) : supN w (U *ᵥ y) = supN w y := by sorry
