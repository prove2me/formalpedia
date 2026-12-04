-- Prove2me | Theorems.hex_b0.hex_4c.Thm_GlobalTheory_FormInner_RatFrame_iff
-- name    : GlobalTheory.FormInner.RatFrame.iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:11:36.227877+00:00
-- url     : https://prove2.me/theorems/b04c909d-0dbf-5b3a-a782-b3bd8c4b5351
-- title:
--   Rat Frame: iff
-- statement:
--   The Rat Frame construction uses the iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrameEquivApply.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrameEquivApply.lean#L51-L53

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_c7.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfReps
import Definitions.hex_dd.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DatumLevelHyperspecialOffFinitePlaces
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Theorems.hex_63.hex_60.Thm_GlobalTheory_Published_Landherr_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
  Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.CoefDuty
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FormInner
variable {D : D7} {V : HSp D} {n : ℕ}

theorem GlobalTheory.FormInner.RatFrame.iff {P : principalLevelFrame.RowPsi V n} (h : RatFrame P) (g) :
    g ∈ ReciprocityTheory.Aut.GQ D.host.E n ↔ ∃ γ, Bridge.ratF V γ = frameEquiv P g := by sorry
