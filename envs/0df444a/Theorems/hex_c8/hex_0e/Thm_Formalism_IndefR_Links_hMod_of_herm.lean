-- Prove2me | Theorems.hex_c8.hex_0e.Thm_Formalism_IndefR_Links_hMod_of_herm
-- name    : Formalism.IndefR.Links.hMod_of_herm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:51:57.561634+00:00
-- url     : https://prove2.me/theorems/c80e6b90-c34e-51b7-8d81-469294fe5ac6
-- title:
--   Links: h Mod of herm
-- statement:
--   The Links construction uses the h Mod of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksExistW.lean#L33-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksExistW.lean#L33-L59

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.PeterssonHilbertSpace
variable {X : Type} [AddCommGroup X] [Module ℂ X]

theorem Formalism.IndefR.Links.hMod_of_herm {C : Submodule ℂ X} {ip : X → X → ℂ} (h : IsHermPos C ip) : ∃ M : HMod X, M.Is C ip := by sorry
