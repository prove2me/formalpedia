-- Prove2me | Theorems.hex_62.hex_bc.Thm_UpperTheory_Lit_Full_redUnique
-- name    : UpperTheory.Lit.Full.redUnique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:16:39.776073+00:00
-- url     : https://prove2.me/theorems/62bc404c-9526-5f30-9a73-f2ca8fc1d39d
-- title:
--   Full: red Unique
-- statement:
--   The Full construction uses the red Unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/FRedUnique.lean#L202-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/FRedUnique.lean#L202-L236

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_ab.hex_6e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FDecompL
import Definitions.hex_66.hex_c3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ParIndSingle
import Definitions.hex_bc.hex_4d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FMultOne
import Definitions.hex_7b.hex_86.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FSocle
import Definitions.hex_7d.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FCount
import Definitions.hex_f1.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FRedUnique
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
open UpperTheory.Lit.Full.RedU

theorem UpperTheory.Lit.Full.redUnique :
    GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.ZelevinskyPolynomialRing → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ρ : IrrGL k), ρ.IsCusp → ∀ (T : Multiset (IrrGL k)), (∀ y ∈ T, y ∈ up ρ) → ∀ x : IrrGL k, HasSupport x.rep T → FirstIn x {ρ} → (∃ 𝔪 : Multiset (Segment k), msupp 𝔪 = T ∧ ∀ Δ ∈ 𝔪, Δ.first = ρ) ∧ ∀ x' : IrrGL k, HasSupport x'.rep T → FirstIn x' {ρ} → x' = x := by sorry
