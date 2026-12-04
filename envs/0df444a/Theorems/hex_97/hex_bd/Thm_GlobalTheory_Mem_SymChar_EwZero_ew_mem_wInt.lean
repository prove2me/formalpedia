-- Prove2me | Theorems.hex_97.hex_bd.Thm_GlobalTheory_Mem_SymChar_EwZero_ew_mem_wInt
-- name    : GlobalTheory.Mem.SymChar.EwZero.ew_mem_wInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:03:49.613357+00:00
-- url     : https://prove2.me/theorems/97bd5495-1a83-51f4-9274-844a75ddafb5
-- title:
--   Ew Zero: ew mem w Int
-- statement:
--   The Ew Zero construction uses the ew mem w Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdempotentMemPlaceIdealSpanOfNeOne.lean#L29-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdempotentMemPlaceIdealSpanOfNeOne.lean#L29-L45

import Mathlib
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubEwMem
import Definitions.hex_60.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFwdPf
import Definitions.hex_4c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMemPlaceIdealSpanOfNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SymChar GlobalTheory.Mem.SymChar.EwZero
variable {D : D7}

theorem GlobalTheory.Mem.SymChar.EwZero.ew_mem_wInt (D : D7) (X : HidaSetting D) (kv : Σ k : Fin 2, D.nd.PlG k)
    (hw : ¬ GlobalTheory.Mem.SymFrame.EwAt X (D.naut.plGw kv.1 kv.2)) :
    X.ew ∈ GlobalTheory.Mem.SymChar.wInt X (D.naut.plGw kv.1 kv.2) := by sorry
