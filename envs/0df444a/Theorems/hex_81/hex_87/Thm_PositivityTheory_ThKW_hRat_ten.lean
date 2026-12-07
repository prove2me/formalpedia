-- Prove2me | Theorems.hex_81.hex_87.Thm_PositivityTheory_ThKW_hRat_ten
-- name    : PositivityTheory.ThKW.hRat_ten
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:29:37.027081+00:00
-- url     : https://prove2.me/theorems/818781e4-a87e-5cc2-8acf-e06e98872541
-- title:
--   Th KW: h Rat ten
-- statement:
--   The Th KW construction uses the h Rat ten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/RowsStackRight.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/RowsStackRight.lean#L64-L73

import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_8d.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsAlt
import Definitions.hex_06.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDualFamilySelfDualHermitianSpace
import Definitions.hex_1e.hex_dd.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_RowsStackRight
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ}

theorem PositivityTheory.ThKW.hRat_ten (JX : Matrix (Fin n) (Fin n) E) (JW JS : Matrix (Fin d) (Fin d) E) (ξ₀ : E) (h : ξ₀ • JS⁻¹ = -JW)
    (M : Matrix (Fin n) (Fin d) E) (t : Fin n → E) (s : Fin d → E) :
    ξ₀ * hRatF σ JS JXᵀ M (ten t s) = -form σ JW (ctr σ JX t M) s := by sorry
