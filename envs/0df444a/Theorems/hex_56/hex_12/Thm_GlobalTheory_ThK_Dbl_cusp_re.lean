-- Prove2me | Theorems.hex_56.hex_12.Thm_GlobalTheory_ThK_Dbl_cusp_re
-- name    : GlobalTheory.ThK.Dbl.cusp_re
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:16:59.54009+00:00
-- url     : https://prove2.me/theorems/561228fa-a3c1-5d99-9ee8-97c465b7b88a
-- title:
--   Dbl: cusp re
-- statement:
--   The Dbl construction uses the cusp re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OrthAn.lean#L217-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/OrthAn.lean#L217-L267

import Definitions.hex_04.hex_84.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CuspLift
import Definitions.hex_64.hex_96.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConvOfCpt
import Definitions.hex_fc.hex_eb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_SigThConst
import Definitions.hex_00.hex_58.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OrthAn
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory.ThKEnd (unipU IsCusp Perp)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χ χ' : Chr F E} {om : Rep σ X W} {r s r' s' : ℕ}

theorem GlobalTheory.ThK.Dbl.cusp_re (I : OrthIn) (p : IsPair B M χ χ' om r s r' s') (h0 : min r s = 0) (X₂ : Spc F E n) (W₂ : Spc F E d)
    (p₂ : IsPair B (X := reS X X₂) (W := reS W W₂) ⟨M.co, M.vac, M.μ, M.dom⟩ χ χ' om r s r' s')
    (hc : ∀ Φ ∈ PolData B M, IsCusp W (M.I om Φ)) {Φ : Fn F n d}
    (hΦ : Φ ∈ PolData B (σ := σ) (X := reS X X₂) (W := reS W W₂) ⟨M.co, M.vac, M.μ, M.dom⟩) : IsCusp W (M.I om Φ) := by sorry
