-- Prove2me | Theorems.hex_53.hex_cd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_two_le_jhMult_590d926d25ff
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_two_le_jhMult_590d926d25ff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:52:39.522821+00:00
-- url     : https://prove2.me/theorems/53cd4c43-988a-5e81-a764-fc6ef6af1403
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TD two le jh Mult 590d926d25ff: P2 M Global Theory Companion Theory Hypotheses  TD two le jh Mult 590d926d25ff
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TD two le jh Mult 590d926d25ff construction uses the P2 M Global Theory Companion Theory Hypotheses  TD two le jh Mult 590d926d25ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L21-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L21-L59

import Mathlib
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicProductEquivProductOfPartitionStatement
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_86.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfJhMultEqOne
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TD
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_two_le_jhMult_590d926d25ff {s N : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin N)
    {B : Representation ℂ (GL (Fin N) k) V} (hB : IsSmooth B) (S : Subrepresentation B)
    {τ : Representation ℂ (Levi k fun a => Fin (d a)) Y} (hτ : τ.IsIrreducible)
    (h1 : IsSubquotient τ (jac e S.toRepresentation)) (h2 : IsSubquotient τ (jac e (subQuot ⊤ S))) :
    2 ≤ jhMult τ (jac e B) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TD».«two_le_jhMult» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_two_le_jhMult_590d926d25ff
