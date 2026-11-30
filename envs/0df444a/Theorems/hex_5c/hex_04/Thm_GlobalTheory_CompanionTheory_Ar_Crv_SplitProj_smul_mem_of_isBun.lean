-- Prove2me | Theorems.hex_5c.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SplitProj_smul_mem_of_isBun
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.SplitProj.smul_mem_of_isBun
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:23:17.146756+00:00
-- url     : https://prove2.me/theorems/5c045ffa-e595-52a1-884e-89b770562def
-- title:
--   Split Proj: smul mem of is Bun
-- statement:
--   The Split Proj construction uses the smul mem of is Bun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigenProjectorsSplitAction.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigenProjectorsSplitAction.lean#L46-L52

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
open GlobalTheory.CompanionTheory.Ar.Crv

theorem GlobalTheory.CompanionTheory.Ar.Crv.SplitProj.smul_mem_of_isBun {K : Type} [Field K] (C : ACurve K) {V : Type} [AddCommGroup V]
    [Module K V] {L : C.I → AddSubgroup V} (hL : IsBun C L) (i : C.I) {c : K}
    (hc : C.v i c ≤ 1) {x : V} (hx : x ∈ L i) : c • x ∈ L i := by sorry
