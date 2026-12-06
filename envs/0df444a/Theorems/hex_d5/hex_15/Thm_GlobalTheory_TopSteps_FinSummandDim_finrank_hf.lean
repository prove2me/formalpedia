-- Prove2me | Theorems.hex_d5.hex_15.Thm_GlobalTheory_TopSteps_FinSummandDim_finrank_hf
-- name    : GlobalTheory.TopSteps.FinSummandDim.finrank_hf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:45:17.425795+00:00
-- url     : https://prove2.me/theorems/d51558ff-d0b8-5f10-a297-087ff2f236b5
-- title:
--   Fin Summand Dim: finrank hf
-- statement:
--   The Fin Summand Dim construction uses the finrank hf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveMaxUnramifiedSubfieldAlgebraMap.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BijectiveMaxUnramifiedSubfieldAlgebraMap.lean#L77-L81

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStableLatticeModIrreducibleEqBot
import Definitions.hex_a2.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveMaxUnramifiedSubfieldAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.FinSummandDim
open Module TensorProduct
open GlobalTheory.AdmLoc GlobalTheory.TopSteps GlobalTheory.TopSteps.FinSummand Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P)

theorem GlobalTheory.TopSteps.FinSummandDim.finrank_hf (hC : S.CrysCalc) :
    finrank S.O ↥(GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.Hf (P.PD S.K) S.Γ) = finrank ↥S.LL.1 (FiniteCohomology (P.PD S.K) (tw S hC).ρ) := by sorry
