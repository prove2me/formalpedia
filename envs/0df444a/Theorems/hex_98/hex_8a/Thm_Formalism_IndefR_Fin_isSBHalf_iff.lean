-- Prove2me | Theorems.hex_98.hex_8a.Thm_Formalism_IndefR_Fin_isSBHalf_iff
-- name    : Formalism.IndefR.Fin.isSBHalf_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:57:21.812129+00:00
-- url     : https://prove2.me/theorems/988adaf6-1606-51f7-b00f-2f8fc0a8d399
-- title:
--   Fin: is SBHalf iff
-- statement:
--   The Fin construction uses the is SBHalf iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceInst.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceInst.lean#L14-L20

import Definitions.hex_fc.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceHeis
import Definitions.hex_76.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D)

theorem Formalism.IndefR.Fin.isSBHalf_iff {e : AE D} {Λ : AddSubgroup (WO S T)} {Φ : WO S T → ℂ} :
    IsSBHalf e Λ Φ ↔ Four.IsSB Λ (halfSub S T e) Φ := by sorry
