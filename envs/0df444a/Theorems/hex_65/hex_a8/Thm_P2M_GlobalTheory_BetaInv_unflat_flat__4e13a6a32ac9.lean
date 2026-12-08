-- Prove2me | Theorems.hex_65.hex_a8.Thm_P2M_GlobalTheory_BetaInv_unflat_flat__4e13a6a32ac9
-- name    : P2M_GlobalTheory_BetaInv_unflat_flat__4e13a6a32ac9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:00:26.91442+00:00
-- url     : https://prove2.me/theorems/65a89d26-46e1-5986-bc79-d6ac3e9bc8a1
-- title:
--   P2 M Global Theory Beta Inv unflat flat  4e13a6a32ac9: P2 M Global Theory Beta Inv unflat flat  4e13a6a32ac9
-- statement:
--   The P2 M Global Theory Beta Inv unflat flat  4e13a6a32ac9 construction uses the P2 M Global Theory Beta Inv unflat flat  4e13a6a32ac9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondDerivComp.lean#L90-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondDerivComp.lean#L90-L90

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_57.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondDerivComp
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ENNReal ContDiff Topology
open GlobalTheory GlobalTheory.BetaInv
variable {ι : Type} [Fintype ι] {p q : ℕ}
omit [Fintype ι]

theorem P2M_GlobalTheory_BetaInv_unflat_flat__4e13a6a32ac9 (z : Pt ι p q) : unflat (flat z) = z := by sorry

alias «GlobalTheory».«BetaInv».«unflat_flat'» := P2M_GlobalTheory_BetaInv_unflat_flat__4e13a6a32ac9
