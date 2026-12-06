-- Prove2me | Theorems.hex_92.hex_f3.Thm_GlobalTheory_Mem_SRe_rp_iso_pair
-- name    : GlobalTheory.Mem.SRe.rp_iso_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:06:45.058688+00:00
-- url     : https://prove2.me/theorems/92f345a6-e955-5bdd-be4e-62ad0d9e8b58
-- title:
--   SRe: rp iso pair
-- statement:
--   The SRe construction uses the rp iso pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsoPairToTermSymm.lean#L70-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsoPairToTermSymm.lean#L70-L104

import Mathlib
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ECure
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_db.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsoPairToTermSymm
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
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2 Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict Formalism.L2.SG.RowDict Formalism.L2.Forms Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.ConcreteSettingExists GlobalTheory.Mem GlobalTheory.Mem.SRe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe
variable {D : D7} (Z : New D) {X : HidaSetting D} (Y : Full X) (u u' : D.what₂.Word)
set_option maxHeartbeats 4000000

theorem GlobalTheory.Mem.SRe.rp_iso_pair : ∀ (D : D7) (Z : New D) (X : HidaSetting D) (Y : Full X) (h : FinX Y) (h' : FinX (reY Z Y))
    (u u' : D.what₂.Word), ∃ e : RP Y u u' ≃ RP (reY Z Y) (wd Z u) (wd Z u'), ∀ q, eRT Z Y u u' q.1.1 = (e q).1.1 ∧
      eRT Z Y u u' q.1.2 = (e q).1.2 ∧ s0T q.l1 q.l2 = s0T (e q).l1 (e q).l2 ∧
      (liftScalar q.l1 q.l2 ↔ liftScalar (e q).l1 (e q).l2) ∧
      pvR h u u' q = pvR h' (wd Z u) (wd Z u') (e q) := by sorry
