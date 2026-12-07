-- Prove2me | Theorems.hex_da.hex_e1.Thm_P2M_GlobalTheory_CompanionTheory_LocAssembly_aeval_map_mat__386e72be5efa
-- name    : P2M_GlobalTheory_CompanionTheory_LocAssembly_aeval_map_mat__386e72be5efa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:30:19.725173+00:00
-- url     : https://prove2.me/theorems/dae1298b-92cd-58e7-8ee9-7e922a212181
-- title:
--   P2 M Global Theory Companion Theory Loc Assembly aeval map mat  386e72be5efa: P2 M Global Theory Companion Theory Loc Assembly aeval map mat  386e72be5efa
-- statement:
--   The P2 M Global Theory Companion Theory Loc Assembly aeval map mat  386e72be5efa construction uses the P2 M Global Theory Companion Theory Loc Assembly aeval map mat  386e72be5efa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DvdOfPhiEqZero.lean#L205-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DvdOfPhiEqZero.lean#L205-L210

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitCentraliserNormElement
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_e7.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjSelfReciprocalOfDvdEllipticPolynomial
import Definitions.hex_ae.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvdOfPhiEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocAssembly
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {k : Type} [CommRing k] [Algebra (maximalRealSubfield E) k]
  {K : Type} [Field K] [Algebra E K]

theorem P2M_GlobalTheory_CompanionTheory_LocAssembly_aeval_map_mat__386e72be5efa {n : ℕ} (M : Matrix (Fin n) (Fin n) E) (p : E[X]) :
    aeval (M.map (algebraMap E K)) (p.map (algebraMap E K)) = (aeval M p).map (algebraMap E K) := by sorry

alias «GlobalTheory».«CompanionTheory».«LocAssembly».«aeval_map_mat'» := P2M_GlobalTheory_CompanionTheory_LocAssembly_aeval_map_mat__386e72be5efa
