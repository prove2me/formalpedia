-- Prove2me | Theorems.hex_7b.hex_71.Thm_Formalism_IndefR_Tow_SobPf_one_mem_KAt
-- name    : Formalism.IndefR.Tow.SobPf.one_mem_KAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:01:18.814684+00:00
-- url     : https://prove2.me/theorems/7b7101b1-b20a-5bd7-b544-28d9570a6886
-- title:
--   Sob Pf: one mem KAt
-- statement:
--   The Sob Pf construction uses the one mem KAt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfAs.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfAs.lean#L31-L32

import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfSt
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf

theorem Formalism.IndefR.Tow.SobPf.one_mem_KAt {n : ℕ} (G s : Matrix (Fin n) (Fin n) ℂ) : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ KAt G s := by sorry
