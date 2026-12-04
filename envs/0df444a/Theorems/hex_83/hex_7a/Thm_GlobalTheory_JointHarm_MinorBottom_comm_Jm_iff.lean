-- Prove2me | Theorems.hex_83.hex_7a.Thm_GlobalTheory_JointHarm_MinorBottom_comm_Jm_iff
-- name    : GlobalTheory.JointHarm.MinorBottom.comm_Jm_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:40:50.052679+00:00
-- url     : https://prove2.me/theorems/837aa385-55d7-5bb3-b6ba-dcb3912c57be
-- title:
--   Minor Bottom: comm Jm iff
-- statement:
--   The Minor Bottom construction uses the comm Jm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMinorProductTranslateJointLowestWeight.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMinorProductTranslateJointLowestWeight.lean#L47-L52

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_3e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMinorProductTranslateJointLowestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.MinorBottom
variable {m : ℕ}

theorem GlobalTheory.JointHarm.MinorBottom.comm_Jm_iff (ε : Fin m → Bool) (k : Matrix (Fin m) (Fin m) ℂ) :
    k * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * k ↔ ∀ a b, k a b ≠ 0 → ε a = ε b := by sorry
