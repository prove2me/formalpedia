-- Prove2me | Theorems.hex_52.hex_01.Thm_PositivityTheory_ThKG_Loc_Cone_kAt_eq
-- name    : PositivityTheory.ThKG.Loc.Cone.kAt_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:46:54.007839+00:00
-- url     : https://prove2.me/theorems/520114f9-741f-5b9c-8c51-89053849c2d2
-- title:
--   Cone: k At eq
-- statement:
--   The Cone construction uses the k At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/ExtendByZeroOnSubsetApplyCoe.lean#L231-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/ExtendByZeroOnSubsetApplyCoe.lean#L231-L237

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_f7.hex_86.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubGen
import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Fub
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc
variable {n : ℕ}

theorem PositivityTheory.ThKG.Loc.Cone.kAt_eq {X : Spc F E n} (K : Subgroup (UA σ X.J)) {R : Type} [Zero R] (ev : AF F → R) {a : AF F} (h : a * a = a)
    (hat : ∀ z : Matrix (Fin n) (Fin n) (AE F E), At ev z ↔ a • z = z) : kAt K ev = part (PU σ X.J) K a := by sorry
