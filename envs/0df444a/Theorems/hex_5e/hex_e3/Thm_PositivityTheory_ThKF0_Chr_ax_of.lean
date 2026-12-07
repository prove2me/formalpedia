-- Prove2me | Theorems.hex_5e.hex_e3.Thm_PositivityTheory_ThKF0_Chr_ax_of
-- name    : PositivityTheory.ThKF0.Chr.ax_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:38:20.864517+00:00
-- url     : https://prove2.me/theorems/5ee35fcf-fe68-51e6-9aea-83f21a68c109
-- title:
--   Chr: ax of
-- statement:
--   The Chr construction uses the ax of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/LawWLevi.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/LawWLevi.lean#L22-L23

import Definitions.hex_e8.hex_da.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_ExistsDoubledUnitaryBlock
import Definitions.hex_d2.hex_99.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DetConjMulVec
import Definitions.hex_fe.hex_4b.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_FrOfFrame
import Definitions.hex_6e.hex_84.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_AdelInt
import Definitions.hex_47.hex_ca.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagLine
import Definitions.hex_70.hex_88.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_DoubledUnitaryCharacterTrivialOfSiegel
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetGramOfHermitianSelfDualLatticeSpace
import Definitions.hex_5a.hex_54.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_LawWLevi
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}

theorem PositivityTheory.ThKF0.Chr.ax_of (hA : PositivityTheory.Mix.AdelSt) {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) : Ax (adeleClass F) ψ := by sorry
