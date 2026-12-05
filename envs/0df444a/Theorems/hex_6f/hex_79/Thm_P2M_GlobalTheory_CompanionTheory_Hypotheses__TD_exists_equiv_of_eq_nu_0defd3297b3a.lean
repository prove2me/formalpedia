-- Prove2me | Theorems.hex_6f.hex_79.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_exists_equiv_of_eq_nu_0defd3297b3a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_exists_equiv_of_eq_nu_0defd3297b3a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:52:30.131633+00:00
-- url     : https://prove2.me/theorems/6f799390-8e74-5e84-8c0a-40bd0d995ae0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TD exists equiv of eq nu 0defd3297b3a: P2 M Global Theory Companion Theory Hypotheses  TD exists equiv of eq nu 0defd3297b3a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TD exists equiv of eq nu 0defd3297b3a construction uses the P2 M Global Theory Companion Theory Hypotheses  TD exists equiv of eq nu 0defd3297b3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L245-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L245-L251

import Mathlib
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicProductEquivProductOfPartitionStatement
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_86.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfJhMultEqOne
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TD
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_exists_equiv_of_eq_nu_0defd3297b3a {p q : ℕ} (x : Irr k p) (y : Irr k q) (c : ℂ)
    (h : IrrGL.of x.π x.smooth x.irr = (IrrGL.of y.π y.smooth y.irr).nu c) :
    ∃ hpq : p = q, Nonempty ((hpq ▸ x : Irr k q).π.Equiv (twist y.π (detChar (Fin q) (absPow k c)))) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TD».«exists_equiv_of_eq_nu» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_exists_equiv_of_eq_nu_0defd3297b3a
