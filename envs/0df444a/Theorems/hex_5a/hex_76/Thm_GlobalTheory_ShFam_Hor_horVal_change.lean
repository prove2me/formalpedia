-- Prove2me | Theorems.hex_5a.hex_76.Thm_GlobalTheory_ShFam_Hor_horVal_change
-- name    : GlobalTheory.ShFam.Hor.horVal_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:20:25.449891+00:00
-- url     : https://prove2.me/theorems/5a7686bf-996a-5124-b1e3-3ba616c24443
-- title:
--   Hor: hor Val change
-- statement:
--   The Hor construction uses the hor Val change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatSectionIsFlat.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatSectionIsFlat.lean#L32-L45

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMarkingsDifferByLevelIsometryStatement
import Definitions.hex_2c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOneStatement
import Definitions.hex_3f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExactStatement
import Definitions.hex_d1.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalFunctionMatrixRelationStatement
import Definitions.hex_ba.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodsInFrameOffBoundaryStatement
import Definitions.hex_db.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodsChangeOfEigenFrameStatement
import Definitions.hex_4c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocallyHolomorphicPeriodsFamilyStatement
import Definitions.hex_79.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHermitianPeriodLatticeBasisSameSignatureStatement
import Definitions.hex_6b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H0NeBotOfHorizontalFunctionStatement
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlat
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_0b.hex_ee.Thm_GlobalTheory_ShFam_HorIso_horVal_change
import Theorems.hex_41.hex_55.Thm_GlobalTheory_ShFam_Hor_PolyBd_PB_det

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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.ShFam.Hor.horVal_change {K : Matrix (m ⊕ n) m ℂ} {C : Matrix n (m ⊕ n) ℂ} {R : Matrix m (m ⊕ n) ℂ}
    {S S' : Matrix (m ⊕ n) n ℂ} (N : Matrix m m ℂ) (M : Matrix n n ℂ) (h : C * K = 0) (hS : C * S = 1)
    (hR : R * (K * N) = 1) (hS' : Mᵀ * C * S' = 1) :
    horVal K C * M.det = horVal (K * N) (Mᵀ * C) * N.det := by sorry
