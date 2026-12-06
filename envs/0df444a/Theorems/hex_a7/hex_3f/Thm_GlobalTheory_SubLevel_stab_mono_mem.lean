-- Prove2me | Theorems.hex_a7.hex_3f.Thm_GlobalTheory_SubLevel_stab_mono_mem
-- name    : GlobalTheory.SubLevel.stab_mono_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:21:10.823287+00:00
-- url     : https://prove2.me/theorems/a73ff41a-38f2-50af-805f-0e3047fb23c1
-- title:
--   Sub Level: stab mono mem
-- statement:
--   The Sub Level construction uses the stab mono mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassPresOfFiniteIndexSubLevel.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ClassPresOfFiniteIndexSubLevel.lean#L28-L34

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_6e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RealSideCharacterMatch
import Definitions.hex_e9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassPresOfFiniteIndexSubLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SubLevel
open Formalism.IndefR.Bridge GlobalTheory.CharChange
variable {G Γ : Type} [Group G] [Group Γ] (ι : Γ →* G)

theorem GlobalTheory.SubLevel.stab_mono_mem {J J' : Subgroup G} (hJ : J' ≤ J) {y k : G} (hk : k ∈ J) {g : Γ}
    (hg : g ∈ stab ι J' (y * k)) : g ∈ stab ι J y := by sorry
