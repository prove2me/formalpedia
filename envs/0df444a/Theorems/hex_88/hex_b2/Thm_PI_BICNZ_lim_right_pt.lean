-- Prove2me | Theorems.hex_88.hex_b2.Thm_PI_BICNZ_lim_right_pt
-- name    : PI.BICNZ.lim_right_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:40:26.737159+00:00
-- url     : https://prove2.me/theorems/88b21a91-f10f-5f5c-a1b7-e5895051822c
-- title:
--   BICNZ: lim right pt
-- statement:
--   The BICNZ construction uses the lim right pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/LimRightLimit.lean#L69-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/LimRightLimit.lean#L69-L89

import Definitions.hex_0a.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_MeasurableTripleProduct
import Definitions.hex_82.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_LimRightLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut
variable {k r : ℕ}

theorem PI.BICNZ.lim_right_pt {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (D : RealPlaceData k r Wp Wq)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Mat k r → (H →L[ℂ] H)) (v' : H) (ξ' : Wq)
    (x : Mt k r × Mt k r) (hh : Matrix.of x.1 ∈ UWset k r D.z') (hm : Matrix.of x.2 ∈ Nset k r) :
    ⟪ξ', Formalism.FourierDecayAlt.ThreeDimData.beInt D.z' cStd D.π' σ v' v' (x.1, conjM (Matrix.of x.1)⁻¹ x.2) ξ'⟫_ℂ =
      Rf D σ v' ξ' x * Complex.exp (Complex.I * ((-lam k r D.z' (Matrix.of x.2) : ℝ) : ℂ)) := by sorry
