-- Prove2me | Theorems.hex_83.hex_2e.Thm_GlobalTheory_EulerTwSplit_split_twCent
-- name    : GlobalTheory.EulerTwSplit.split_twCent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:06:49.994391+00:00
-- url     : https://prove2.me/theorems/832e574a-5a21-5ba2-a886-7fec3a136206
-- title:
--   Euler Tw Split: split tw Cent
-- statement:
--   The Euler Tw Split construction uses the split tw Cent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocGLMemKglob.lean#L69-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocGLMemKglob.lean#L69-L148

import Mathlib
import Definitions.hex_df.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPcRatFMem
import Definitions.hex_2d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaxCompactGLOfCommuteEtaleCharpolyBounded
import Definitions.hex_cf.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjEtaleMemCentralizerMulIntegralGL
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertIntegralTwistedConjugatesTwistedCentralizer
import Definitions.hex_90.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryPointOfLocalFamily
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocGLMemKglob
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EulerTwSplit
open GlobalTheory.EulerTw GlobalTheory.EulerTwU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
local notation "PC[" v "]" => GeneralLinearGroup.map (pLoc E v)

theorem GlobalTheory.EulerTwSplit.split_twCent : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (u : Pl E), GlobalTheory.EulerTw.cPl E u ≠ u → ∀ D : GL (Fin n) (Af E), (∀ v ∈ GlobalTheory.EulerTw.orb E u, (GeneralLinearGroup.map (pLoc E v) D ∈ GlobalTheory.LFun.KGL v n ∧ GeneralLinearGroup.map (pLoc E v) (D * thF E n D) ∈ GlobalTheory.LFun.KGL v n ∧ ∃ a b : (v.adicCompletion E)[X], (∀ i, a.coeff i ∈ v.adicCompletionIntegers E) ∧ (∀ i, b.coeff i ∈ v.adicCompletionIntegers E) ∧ a * (GeneralLinearGroup.map (pLoc E v) (D * thF E n D)).val.charpoly + b * derivative (GeneralLinearGroup.map (pLoc E v) (D * thF E n D)).val.charpoly = 1)) → ∀ y, y⁻¹ * GlobalTheory.EulerTw.pfU E n u D * GlobalTheory.EulerTw.thU E n u y ∈ GlobalTheory.EulerTw.KU E n u → ∃ t ∈ twCent (GlobalTheory.EulerTw.thU E n u) (GlobalTheory.EulerTw.pfU E n u D), ∃ k ∈ GlobalTheory.EulerTw.KU E n u, y = t * k := by sorry
