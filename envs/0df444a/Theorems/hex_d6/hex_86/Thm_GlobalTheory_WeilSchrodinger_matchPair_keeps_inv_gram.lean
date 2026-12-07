-- Prove2me | Theorems.hex_d6.hex_86.Thm_GlobalTheory_WeilSchrodinger_matchPair_keeps_inv_gram
-- name    : GlobalTheory.WeilSchrodinger.matchPair_keeps_inv_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:59.365186+00:00
-- url     : https://prove2.me/theorems/d68669f2-9fbf-5a76-a112-c468ae346526
-- title:
--   Weil Schrodinger: match Pair keeps inv gram
-- statement:
--   The Weil Schrodinger construction uses the match Pair keeps inv gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryPairOfTransposedGramInverseGram.lean#L57-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryPairOfTransposedGramInverseGram.lean#L57-L77

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_43.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPairOfTransposedGramInverseGram
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.WeilSchrodinger

theorem GlobalTheory.WeilSchrodinger.matchPair_keeps_inv_gram (D : D7) (S : HSp D) (JB : Matrix (Fin S.rank) (Fin S.rank) D.host.E)
    (ξ : AF D.host.F ⊗[D.host.F] D.host.E)
    (hB : ξ • incM D.host.F JB = incM D.host.F (D.host.xi0 • S.gram⁻¹)) (b : GlobalTheory.WeilM.UG (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) (incM D.host.F JB)) :
    b.1.1ᵀ * incM D.host.F S.gram⁻¹ * b.1.1.map (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) = incM D.host.F S.gram⁻¹ := by sorry
