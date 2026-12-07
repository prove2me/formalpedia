-- Prove2me | Theorems.hex_99.hex_01.Thm_GlobalTheory_CompanionTheory_CuspHeight_Ht_smul
-- name    : GlobalTheory.CompanionTheory.CuspHeight.Ht_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:19.192771+00:00
-- url     : https://prove2.me/theorems/99019175-530c-5b5b-8891-a21462ad2c3a
-- title:
--   Cusp Height: Ht smul
-- statement:
--   The Cusp Height construction uses the Ht smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnTranslateFd.lean#L116-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnTranslateFd.lean#L116-L133

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_18.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnTranslateFd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology Asymptotics
open scoped MatrixGroups ModularForm Modular ENNReal NNReal Pointwise
open ConjAct
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspHeight

theorem GlobalTheory.CompanionTheory.CuspHeight.Ht_smul (σ : SL(2, ℤ)) (τ : ℍ) :
    Ht (σ • τ) = (‖((σ 1 0 : ℤ) : ℂ) * (τ : ℂ) + (σ 1 1 : ℤ)‖ ^ 2 +
      ‖((σ 0 0 : ℤ) : ℂ) * (τ : ℂ) + (σ 0 1 : ℤ)‖ ^ 2) / τ.im := by sorry
