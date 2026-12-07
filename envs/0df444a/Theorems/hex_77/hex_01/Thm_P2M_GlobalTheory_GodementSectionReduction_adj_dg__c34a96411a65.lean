-- Prove2me | Theorems.hex_77.hex_01.Thm_P2M_GlobalTheory_GodementSectionReduction_adj_dg__c34a96411a65
-- name    : P2M_GlobalTheory_GodementSectionReduction_adj_dg__c34a96411a65
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T20:52:26.963696+00:00
-- url     : https://prove2.me/theorems/77011be0-9751-5cbf-a51e-6a5e3274553a
-- title:
--   P2 M Global Theory Godement Section Reduction adj dg  c34a96411a65: P2 M Global Theory Godement Section Reduction adj dg  c34a96411a65
-- statement:
--   The P2 M Global Theory Godement Section Reduction adj dg  c34a96411a65 construction uses the P2 M Global Theory Godement Section Reduction adj dg  c34a96411a65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SummableOfCount.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SummableOfCount.lean#L114-L115

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_55.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerInductionLaw
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SummableOfCount
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal TensorProduct
open NumberField Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.Eis.Conv GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GodementSectionReduction
variable {D : D7} {T T₀ : HSp D} {r : ℕ}

theorem P2M_GlobalTheory_GodementSectionReduction_adj_dg__c34a96411a65 (l : Fin r → ℤ) : adj (dg (hf D) l).1 = (dg (hf D) l).1 := by sorry

alias «GlobalTheory».«GodementSectionReduction».«adj_dg'» := P2M_GlobalTheory_GodementSectionReduction_adj_dg__c34a96411a65
