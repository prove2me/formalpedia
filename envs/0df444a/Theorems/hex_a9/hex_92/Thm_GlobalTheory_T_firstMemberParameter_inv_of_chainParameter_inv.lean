-- Prove2me | Theorems.hex_a9.hex_92.Thm_GlobalTheory_T_firstMemberParameter_inv_of_chainParameter_inv
-- name    : GlobalTheory.T.firstMemberParameter_inv_of_chainParameter_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:46:50.36711+00:00
-- url     : https://prove2.me/theorems/a9922db0-7fa8-5fc9-8c38-aabe91bcad42
-- title:
--   T: first Member Parameter inv of chain Parameter inv
-- statement:
--   The T construction uses the first Member Parameter inv of chain Parameter inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FirstMemberParameterInvOfChainParameterInvStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FirstMemberParameterInvOfChainParameterInvStatement.lean#L11-L12

import Mathlib
import Definitions.hex_01.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberParameterInvOfChainParameterInv
import Definitions.hex_b7.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsLevMeas
import Definitions.hex_6a.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UpNeNSOfUpNe
import Definitions.hex_15.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberParameterInvOfChainParameterInvStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.ChainTw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.firstMemberParameter_inv_of_chainParameter_inv : ∀ (D : D7) (c : Com D), c.Is → ∀ j ≤ D.R.m, ∀ (B : GlobalTheory.LFun.Fam D.host.E), ∀ w ∉ (GlobalTheory.LFun.above D.host.E (c.S : Set (HeightOneSpectrum (𝓞 D.host.F)))), chainPar c B j (Formalism.DivisionValues.conjPl w) = (chainPar c B j w).map (·⁻¹) → B (Formalism.DivisionValues.conjPl w) = (B w).map (·⁻¹) := by sorry
