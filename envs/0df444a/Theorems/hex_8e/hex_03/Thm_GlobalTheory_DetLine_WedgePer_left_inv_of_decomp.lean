-- Prove2me | Theorems.hex_8e.hex_03.Thm_GlobalTheory_DetLine_WedgePer_left_inv_of_decomp
-- name    : GlobalTheory.DetLine.WedgePer.left_inv_of_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:54:04.826691+00:00
-- url     : https://prove2.me/theorems/8e03a1c2-fb39-57f6-a58a-e63e7335bfaa
-- title:
--   Wedge Per: left inv of decomp
-- statement:
--   The Wedge Per construction uses the left inv of decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerValMulWedgeCoord.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerValMulWedgeCoord.lean#L18-L30

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_78.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomologyWedgeCoordinateNonzero
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExact
import Definitions.hex_e6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerValMulWedgeCoord
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open scoped Matrix
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.WedgePer
open GlobalTheory.DetLine.WedgeCoord GlobalTheory.ShFam.HodgeSeq

theorem GlobalTheory.DetLine.WedgePer.left_inv_of_decomp {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Γ : Matrix (m ⊕ n) (m ⊕ n) ℂ) (C M : Matrix n (m ⊕ n) ℂ) (C' M' : Matrix m (m ⊕ n) ℂ) (hΓ : Γ.det ≠ 0)
    (h : Γ = Cᵀ * M + M'ᵀ * C') : M' * ((Γᵀ)⁻¹ * C'ᵀ) = 1 := by sorry
