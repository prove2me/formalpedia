-- Prove2me | Theorems.hex_c3.hex_90.Thm_P2M_GlobalTheory_MatKerCokernel_matAct_apply__7e1037c87d87
-- name    : P2M_GlobalTheory_MatKerCokernel_matAct_apply__7e1037c87d87
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:24:52.394336+00:00
-- url     : https://prove2.me/theorems/c3905b6c-03a6-44d9-b3c6-71d7bb1a1215
-- title:
--   P2 M Global Theory Mat Ker Cokernel mat Act apply  7e1037c87d87: P2 M Global Theory Mat Ker Cokernel mat Act apply  7e1037c87d87
-- statement:
--   The P2 M Global Theory Mat Ker Cokernel mat Act apply  7e1037c87d87 construction uses the P2 M Global Theory Mat Ker Cokernel mat Act apply  7e1037c87d87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CokEquivOfExact.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CokEquivOfExact.lean#L20-L21

import Mathlib
import Definitions.hex_5c.hex_77.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Small2
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_fc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokEquivOfExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo
open GlobalTheory GlobalTheory.MatKerCokernel
variable {R : Type} [CommRing R] {a : ℕ}

theorem P2M_GlobalTheory_MatKerCokernel_matAct_apply__7e1037c87d87 {B : Type} [AddCommGroup B] [Module R B] (Φ : Matrix (Fin a) (Fin a) R)
    (u : Fin a → B) (i : Fin a) : matAct Φ u i = ∑ j, Φ i j • u j := by sorry

alias «GlobalTheory».«MatKerCokernel».«matAct_apply'» := P2M_GlobalTheory_MatKerCokernel_matAct_apply__7e1037c87d87
