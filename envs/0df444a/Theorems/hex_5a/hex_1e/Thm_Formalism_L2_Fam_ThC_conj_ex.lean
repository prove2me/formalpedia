-- Prove2me | Theorems.hex_5a.hex_1e.Thm_Formalism_L2_Fam_ThC_conj_ex
-- name    : Formalism.L2.Fam.ThC.conj_ex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:59:13.146682+00:00
-- url     : https://prove2.me/theorems/5a1e025a-ea30-53f2-9a33-3c70cae35922
-- title:
--   Th C: conj ex
-- statement:
--   The Th C construction uses the conj ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCW.lean#L334-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCW.lean#L334-L367

import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.L2.Fam.ThC.conj_ex {M : Type} [AddCommGroup M] [Module ℂ M] (K : Submodule ℂ M) :
    ∃ c : M → M, (∀ x y, c (x + y) = c x + c y) ∧ (∀ (a : ℂ) x, c (a • x) = star a • c x) ∧ (∀ x, c (c x) = x) ∧
      ∀ x ∈ K, c x ∈ K := by sorry
