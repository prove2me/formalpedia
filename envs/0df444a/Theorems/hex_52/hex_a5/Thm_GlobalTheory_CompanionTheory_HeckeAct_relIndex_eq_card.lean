-- Prove2me | Theorems.hex_52.hex_a5.Thm_GlobalTheory_CompanionTheory_HeckeAct_relIndex_eq_card
-- name    : GlobalTheory.CompanionTheory.HeckeAct.relIndex_eq_card
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:24:06.655951+00:00
-- url     : https://prove2.me/theorems/52a582a3-384b-5c0f-acfb-d3298ac1df5f
-- title:
--   Hecke Act: rel Index eq card
-- statement:
--   The Hecke Act construction uses the rel Index eq card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelIndexEqCard.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelIndexEqCard.lean#L40-L53

import Mathlib
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_7e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintEqOfLe
import Definitions.hex_8c.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompactStatement
import Definitions.hex_b5.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMulSum
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusHalfLeviAbsDet
import Definitions.hex_e4.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexEqCard
import Theorems.hex_cc.hex_9f.Thm_GlobalTheory_CompanionTheory_IntDec_relIndex_eq_card
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeAct

theorem GlobalTheory.CompanionTheory.HeckeAct.relIndex_eq_card {G : Type} [Group G] (K K' : Subgroup G) (X : Finset G) (hXK : ∀ x ∈ X, x ∈ K)
    (hX : ∀ k ∈ K, ∃! x ∈ X, x⁻¹ * k ∈ K') : K'.relIndex K = X.card := by sorry
