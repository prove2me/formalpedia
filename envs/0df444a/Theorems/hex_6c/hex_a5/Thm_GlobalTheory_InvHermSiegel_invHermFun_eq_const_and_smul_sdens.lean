-- Prove2me | Theorems.hex_6c.hex_a5.Thm_GlobalTheory_InvHermSiegel_invHermFun_eq_const_and_smul_sdens
-- name    : GlobalTheory.InvHermSiegel.invHermFun_eq_const_and_smul_sdens
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:32:45.915066+00:00
-- url     : https://prove2.me/theorems/6ca58f8c-a73a-5499-85ab-8171d3983c10
-- title:
--   Inv Herm Siegel: inv Herm Fun eq const and smul sdens
-- statement:
--   The Inv Herm Siegel construction uses the inv Herm Fun eq const and smul sdens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticInvariantHermitianFunction.lean#L114-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticInvariantHermitianFunction.lean#L114-L186

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Definitions.hex_76.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDefEqMulTransposeStatement
import Definitions.hex_68.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionFormulaAndDerivativeStatement
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticFixingIWithDerivativeStatement
import Definitions.hex_b8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelDensityInvariantAffineStatement
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticInvariantHermitianFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvHermSiegel

theorem GlobalTheory.InvHermSiegel.invHermFun_eq_const_and_smul_sdens : ∀ (g : ℕ) (F : symMat g → symMat g → Ext (1 + 1)), IsHermFun g F →
    (∀ γ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g, IsInvFun F γ) → ∃ t l : ℝ, ∀ s ∈ siegel g, ∀ v : symMat g,
      F s v ∅ = t ∧ F s v Finset.univ = Complex.I * (l * sdens (tauU s) (tauU v) : ℝ) := by sorry
