-- Prove2me | Theorems.hex_98.hex_d5.Thm_GlobalTheory_BoundedFundDomain_continuousAt_majMat
-- name    : GlobalTheory.BoundedFundDomain.continuousAt_majMat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:59:37.192495+00:00
-- url     : https://prove2.me/theorems/98d5a20e-cfbc-56e7-9fb4-60aa5d2697b5
-- title:
--   Bounded Fund Domain: continuous At maj Mat
-- statement:
--   The Bounded Fund Domain construction uses the continuous At maj Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulConjTransposeEq.lean#L108-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulConjTransposeEq.lean#L108-L126

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMoebZero
import Definitions.hex_33.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulConjTransposeEq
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
open scoped ComplexOrder ENNReal Topology
open GlobalTheory GlobalTheory.BoundedFundDomain
variable {p q : ℕ}

theorem GlobalTheory.BoundedFundDomain.continuousAt_majMat {w : Matrix (Fin p) (Fin q) ℂ} (hw : w ∈ hcDom p q) : ContinuousAt majMat w := by sorry
