-- Prove2me | Theorems.hex_c6.hex_ab.Thm_PositivityTheory_ThKCT_exists_iso
-- name    : PositivityTheory.ThKCT.exists_iso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:56:02.96231+00:00
-- url     : https://prove2.me/theorems/c6abdedd-4e59-52a3-b703-2780c926a78e
-- title:
--   Th KCT: exists iso
-- statement:
--   The Th KCT construction uses the exists iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/Unfold.lean#L23-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/Unfold.lean#L23-L42

import Definitions.hex_7b.hex_bc.Def_Development_WeilBound_ThetaLifts_SmallCones_FcCols
import Definitions.hex_13.hex_93.Def_Development_WeilBound_ThetaLifts_SmallCones_UnfMain
import Definitions.hex_20.hex_ac.Def_Development_WeilBound_ThetaLifts_SmallCones_StabDec
import Definitions.hex_74.hex_6c.Def_Development_WeilBound_ThetaLifts_SmallCones_IdeleTop
import Definitions.hex_ec.hex_51.Def_Development_WeilBound_ThetaLifts_SmallCones_Unfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Fr Unf
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKCT.exists_iso {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {g : UA σ J} (hg : g ∈ ratU σ J) {x : Fin n → E} (h0 : x ≠ 0)
    (hx : form σ J x x = 0) : ∃ z : Fin n → E, z ≠ 0 ∧ form σ J z z = 0 ∧ incV F z = mat g *ᵥ incV F x := by sorry
