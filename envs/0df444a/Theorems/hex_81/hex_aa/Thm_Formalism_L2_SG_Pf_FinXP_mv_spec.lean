-- Prove2me | Theorems.hex_81.hex_aa.Thm_Formalism_L2_SG_Pf_FinXP_mv_spec
-- name    : Formalism.L2.SG.Pf.FinXP.mv_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:15:48.349155+00:00
-- url     : https://prove2.me/theorems/81aa603f-aed1-57b4-9b16-4ee492797a71
-- title:
--   Fin XP: mv spec
-- statement:
--   The Fin XP construction uses the mv spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairTiesPf.lean#L355-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairTiesPf.lean#L355-L364

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
open Formalism.L2.SG.TermTieOf

theorem Formalism.L2.SG.Pf.FinXP.mv_spec {s : TT Y u u'} {t : RT Y u u'} (h : s.toTerm = t) :
    s.lam = t.lam ∧ ∃ n ∈ NLam t.lam (lf D (X.Fu u)), ∃ m ∈ NLam t.lam s.frame,
      (∀ a, frame (repF t) a = n (m (frame s.frame a))) ∧ (repF t).zt = n (m s.frame.zt) ∧
      mvOf t.lam (lf D (X.Fu u)) s.frame (repF t) = n * m := by sorry
