-- Prove2me | Theorems.hex_7d.hex_a9.Thm_PositivityTheory_ThKCT_Line_contract
-- name    : PositivityTheory.ThKCT.Line.contract
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:13:30.093622+00:00
-- url     : https://prove2.me/theorems/7da9e81e-5693-5329-a4fd-be8283651fc6
-- title:
--   Line: contract
-- statement:
--   The Line construction uses the contract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/LineInt.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/LineInt.lean#L25-L36

import Definitions.hex_58.hex_ff.Def_Development_WeilBound_ThetaLifts_SmallCones_NormPiInfSmul
import Definitions.hex_b3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleFormAdelicThetaSum
import Definitions.hex_ef.hex_6f.Def_Development_WeilBound_ThetaLifts_SmallCones_LineInt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField.mixedEmbedding
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.HeisSchA PositivityTheory.ThKCT.Ad PositivityTheory.ThKEst
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKCT.Line
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d}

theorem PositivityTheory.ThKCT.Line.contract {B : Base F E} {M : Model σ X W} (hM : M.IsGood B.ψ) {Φ : Fn F n d} (hΦ : Φ ∈ M.So B.ψ B.τ₁)
    (x : Fin n × Fin d → mixedSpace F) : (fun y : Fin n × Fin d → Af F => Φ fun i => pt (x i) (y i)) ∈ soSub B M := by sorry
