-- Prove2me | Theorems.hex_9e.hex_3d.Thm_GlobalTheory_MBLow_Cl_termsum_half_aF
-- name    : GlobalTheory.MBLow.Cl.termsum_half_aF
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T08:46:04.971177+00:00
-- url     : https://prove2.me/theorems/9e3d7066-520b-50d1-8a4f-e2f2aa47e5ab
-- title:
--   Cl: termsum half a F
-- statement:
--   The Cl construction uses the termsum half a F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TermsumTrFacDifferentiable.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TermsumTrFacDifferentiable.lean#L42-L48

import Mathlib
import Definitions.hex_25.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCharEntireNeZeroAutomorphyStatement
import Definitions.hex_a3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCharBlockPeriodMatrixFourierJacobiExpansionStatement
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierJacobiExpansionFderivTermwiseStatement
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_a6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermsumTrFacDifferentiable
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl

theorem GlobalTheory.MBLow.Cl.termsum_half_aF {N : NumD ℂ} {g' r g : ℕ} {bX : Module.Basis (Fin r) ℤ N.X} (d : CD N g' r bX)
    (σ : Fin g ≃ Fin g' ⊕ Fin r) : Half (d.aF σ) := by sorry
