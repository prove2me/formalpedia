-- Prove2me | Theorems.hex_8a.hex_1a.Thm_GlobalTheory_EtaJoin_SpecProj_le_iSup_of_dichotomy
-- name    : GlobalTheory.EtaJoin.SpecProj.le_iSup_of_dichotomy
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:36:57.98775+00:00
-- url     : https://prove2.me/theorems/8a1a145b-fbe6-5a1f-bfc4-f5549ba8d86f
-- title:
--   Spec Proj: le i Sup of dichotomy
-- statement:
--   The Spec Proj construction uses the le i Sup of dichotomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpecPrOfZSpecTypeTie.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpecPrOfZSpecTypeTie.lean#L9-L19

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecPrOfZSpecTypeTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
open GlobalTheory GlobalTheory.EtaJoin GlobalTheory.EtaJoin.SpecProj

theorem GlobalTheory.EtaJoin.SpecProj.le_iSup_of_dichotomy {V ι : Type} [AddCommGroup V] [Module ℂ V] (T : ι → Submodule ℂ V) (A B : Submodule ℂ V)
    (hd : Disjoint A B) (ht : ⨆ P, T P = ⊤) (h : ∀ P, T P ≤ A ∨ T P ≤ B) : A ≤ ⨆ P ∈ {P | T P ≤ A}, T P := by sorry
