-- Prove2me | Theorems.hex_b2.hex_a4.Thm_Formalism_L2_Fam_ThC_cmp_cM
-- name    : Formalism.L2.Fam.ThC.cmp_cM
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:02:41.765162+00:00
-- url     : https://prove2.me/theorems/b2a421b9-cdd7-54fd-8509-032b8f85bec3
-- title:
--   Th C: cmp c M
-- statement:
--   The Th C construction uses the cmp c M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L203-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L203-L206

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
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
variable {V W : HSp D}

theorem Formalism.L2.Fam.ThC.cmp_cM (τ : D.what₂.Tau) {m n : ℕ} (M : Matrix (Fin m) (Fin n) (AE D)) :
    (cM M).map (cmpAt D τ) = ((M.map (cmpAt D τ))ᴴ)ᵀ := by sorry
