-- Prove2me | Theorems.hex_b3.hex_35.Thm_P2M_GlobalTheory_CompanionTheory_ProdSubquot_prod__isSubquotient_3751f5f40fc3
-- name    : P2M_GlobalTheory_CompanionTheory_ProdSubquot_prod__isSubquotient_3751f5f40fc3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:43:07.01828+00:00
-- url     : https://prove2.me/theorems/b335bb2f-af89-5bad-ad0c-9d5e1b7a8455
-- title:
--   P2 M Global Theory Companion Theory Prod Subquot prod  is Subquotient 3751f5f40fc3: P2 M Global Theory Companion Theory Prod Subquot prod  is Subquotient 3751f5f40fc3
-- statement:
--   The P2 M Global Theory Companion Theory Prod Subquot prod  is Subquotient 3751f5f40fc3 construction uses the P2 M Global Theory Companion Theory Prod Subquot prod  is Subquotient 3751f5f40fc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSubquotientExtTensorRight.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsSubquotientExtTensorRight.lean#L50-L59

import Mathlib
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_cc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSubquotientExtTensorRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.Exponents
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ProdSubquot
open TensorProduct

theorem P2M_GlobalTheory_CompanionTheory_ProdSubquot_prod__isSubquotient_3751f5f40fc3 : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (U U' W W' : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U'] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] (σ : Representation ℂ (GL (Fin r) k) U) (σ' : Representation ℂ (GL (Fin r) k) U') (ρ : Representation ℂ (GL (Fin t) k) W) (ρ' : Representation ℂ (GL (Fin t) k) W'), IsSmooth σ' → IsSmooth ρ' → IsSubquotient σ σ' → IsSubquotient ρ ρ' → IsSubquotient (prod₂ σ ρ) (prod₂ σ' ρ') := by sorry

alias «GlobalTheory».«CompanionTheory».«ProdSubquot».«prod₂_isSubquotient» := P2M_GlobalTheory_CompanionTheory_ProdSubquot_prod__isSubquotient_3751f5f40fc3
