-- Prove2me | Theorems.hex_73.hex_1c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isIrreducible_of_jhMult_eq_one_32000b50d3aa
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isIrreducible_of_jhMult_eq_one_32000b50d3aa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:51:11.568584+00:00
-- url     : https://prove2.me/theorems/731c598f-a13c-527a-9ab7-f79fada22928
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  TD is Irreducible of jh Mult eq one 32000b50d3aa: P2 M Global Theory Companion Theory Hypotheses  TD is Irreducible of jh Mult eq one 32000b50d3aa
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  TD is Irreducible of jh Mult eq one 32000b50d3aa construction uses the P2 M Global Theory Companion Theory Hypotheses  TD is Irreducible of jh Mult eq one 32000b50d3aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L61-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsIrreducibleOfJhMultEqOne.lean#L61-L109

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isIrreducible_of_jhMult_eq_one_32000b50d3aa {s N : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin N)
    {B : Representation ℂ (GL (Fin N) k) V} (hB : IsSmooth B)
    {τ : Representation ℂ (Levi k fun a => Fin (d a)) Y} (hτ : τ.IsIrreducible)
    (h1 : jhMult τ (jac e B) = 1)
    (occ : ∀ {U : Type} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ (GL (Fin N) k) U),
      Nontrivial U → IsSubquotient ρ B → IsSubquotient τ (jac e ρ)) : B.IsIrreducible := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«TD».«isIrreducible_of_jhMult_eq_one» := P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isIrreducible_of_jhMult_eq_one_32000b50d3aa
