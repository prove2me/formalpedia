-- Prove2me | Theorems.hex_b2.hex_e4.Thm_GlobalTheory_CompanionTheory_HeckePartial_prod_eps
-- name    : GlobalTheory.CompanionTheory.HeckePartial.prod_eps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:20.799053+00:00
-- url     : https://prove2.me/theorems/b2e4fcb2-7c1a-5cf4-8f09-41b7473b7867
-- title:
--   Hecke Partial: prod eps
-- statement:
--   The Hecke Partial construction uses the prod eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalFunctionalEquationH1.lean#L225-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalFunctionalEquationH1.lean#L225-L248

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalFunctionalEquationH1
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar partialLFunction coe_localChar continuous_localChar)
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckePartial

theorem GlobalTheory.CompanionTheory.HeckePartial.prod_eps (c : HeckeCharacter ℚ) (S : Finset Pl) (hψ : ∀ v, IsStd (localAdelicChar ℚ v))
    (hS : ∀ v ∉ S, IsUnramifiedChar (localChar c v)) (s : ℂ) :
    ∏ v ∈ S, localEpsilon (localChar c v) (localAdelicChar ℚ v) s =
      (∏ᶠ v, localEpsilon (localChar c v) (localAdelicChar ℚ v) (1 / 2)) *
        (c.discrNormConductor : ℂ) ^ (1 / 2 - s) := by sorry
