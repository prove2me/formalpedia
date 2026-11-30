-- Prove2me | Theorems.hex_8d.hex_13.Thm_GlobalTheory_Mem_Top_nonempty_objects_iff
-- name    : GlobalTheory.Mem.Top.nonempty_objects_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:53:39.31357+00:00
-- url     : https://prove2.me/theorems/8d135fe1-e81e-5686-bb2c-fbb32379ef8a
-- title:
--   Top: nonempty objects iff
-- statement:
--   The Top construction uses the nonempty objects iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L123-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PointPropertyEqSizeFree.lean#L123-L135

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField

theorem GlobalTheory.Mem.Top.nonempty_objects_iff (D : D7) : Nonempty (Obj2 D) ↔
    Nonempty (ThetaX D) ∧ Nonempty (ErrX D) ∧ Nonempty (NChoice D) ∧ Nonempty (ThData D) ∧
      Nonempty (LevelData D) ∧ Nonempty (DivX D) ∧ (∃ P : BaseLevelRowSide D, Nonempty (AmbForm D P.s)) ∧
      Nonempty (AmbForm D (RowSide.sharp D)) ∧
      Nonempty (letI := D.host.cmStar; GlobalTheoryTheory.GenusMassVolumes.GaugeFam D.host.F D.host.E D.sp.cm.sig) ∧
      ∃ (gatT : GatTies D) (cmp : LatCmp D) (tw : TwForms D) (Gy : G.LatInst D),
        Nonempty (∀ u w (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
          haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
          LocalToGlobal₂ D gatT cmp tw u w h (Gy.Ch u w h)) := by sorry
