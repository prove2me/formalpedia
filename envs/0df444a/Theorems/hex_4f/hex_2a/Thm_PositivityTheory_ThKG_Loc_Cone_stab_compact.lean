-- Prove2me | Theorems.hex_4f.hex_2a.Thm_PositivityTheory_ThKG_Loc_Cone_stab_compact
-- name    : PositivityTheory.ThKG.Loc.Cone.stab_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:46:42.165509+00:00
-- url     : https://prove2.me/theorems/4f2a4d4a-6437-51b0-9939-f1f850b480b5
-- title:
--   Cone: stab compact
-- statement:
--   The Cone construction uses the stab compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/ExtendByZeroOnSubsetApplyCoe.lean#L248-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/ExtendByZeroOnSubsetApplyCoe.lean#L248-L252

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

theorem PositivityTheory.ThKG.Loc.Cone.stab_compact (hS : StabEx) {B : Base F E} {X : Spc F E n} {r s : ℕ} (hB : B.IsGood σ) (hX : X.IsHerm σ B r s)
    {K : Subgroup (UA σ X.J)} (hK : IsStab B K) : IsCompact (K : Set (UA σ X.J)) := by sorry
