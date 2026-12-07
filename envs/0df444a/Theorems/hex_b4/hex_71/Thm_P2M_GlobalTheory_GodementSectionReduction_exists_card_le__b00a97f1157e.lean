-- Prove2me | Theorems.hex_b4.hex_71.Thm_P2M_GlobalTheory_GodementSectionReduction_exists_card_le__b00a97f1157e
-- name    : P2M_GlobalTheory_GodementSectionReduction_exists_card_le__b00a97f1157e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:58:23.276374+00:00
-- url     : https://prove2.me/theorems/b471623c-3ef7-50e8-bcbc-cbef8a3338fe
-- title:
--   P2 M Global Theory Godement Section Reduction exists card le  b00a97f1157e: P2 M Global Theory Godement Section Reduction exists card le  b00a97f1157e
-- statement:
--   The P2 M Global Theory Godement Section Reduction exists card le  b00a97f1157e construction uses the P2 M Global Theory Godement Section Reduction exists card le  b00a97f1157e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GodementSectionInvariantConvergent.lean#L202-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GodementSectionInvariantConvergent.lean#L202-L212

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_55.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerInductionLaw
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SummableOfCount
import Definitions.hex_4e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GodementSectionInvariantConvergent
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open Formalism.UG (bc)
variable {D : D7} {T T₀ : HSp D} {r : ℕ}
variable (d : HypDec T T₀ r)

theorem P2M_GlobalTheory_GodementSectionReduction_exists_card_le__b00a97f1157e {Q : Type} {Z w : Q → GA D T} (hZ : ∀ q, Z q ∈ GQ T) (hi : Function.Injective Z) (hw : Bdd w) :
    ∃ N : ℕ, ∀ (z : GA D T) (S : Finset Q), (∀ q ∈ S, Z q = z * w q) → S.card ≤ N := by sorry

alias «GlobalTheory».«GodementSectionReduction».«exists_card_le'» := P2M_GlobalTheory_GodementSectionReduction_exists_card_le__b00a97f1157e
