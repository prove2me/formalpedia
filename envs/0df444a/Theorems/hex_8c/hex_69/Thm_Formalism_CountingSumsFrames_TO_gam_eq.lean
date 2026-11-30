-- Prove2me | Theorems.hex_8c.hex_69.Thm_Formalism_CountingSumsFrames_TO_gam_eq
-- name    : Formalism.CountingSumsFrames.TO.gam_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:35:22.401184+00:00
-- url     : https://prove2.me/theorems/8c69d796-eeed-41ba-9a72-a3d1f5e10e95
-- title:
--   TO: gam eq
-- statement:
--   The TO construction uses the gam eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/TieOps.lean#L1647-L1657
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PolynomialDimension/MultinomialDepth/TieOps.lean#L1647-L1657

import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
import Definitions.hex_2a.hex_c1.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_WeightSpaceDimensionMonotone
import Definitions.hex_93.hex_dc.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamInt
import Definitions.hex_5d.hex_49.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_LieMat
import Definitions.hex_c9.hex_c7.Def_Formalism_PolynomialDimension_MultinomialDepth_TieOps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CountingSumsFrames Formalism.CountingSumsFrames.TO
open Formalism.GM Formalism.GM.M Formalism.GM.DimensionMonotonicity MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {N r : ℕ}
variable [NeZero N] (LL : Letters N) (T : TieData) (hadm : T.Admissible LL) (i : Fin T.t)
include hadm

theorem Formalism.CountingSumsFrames.TO.gam_eq (ρ : Fin r) (n : Fin T.t → ℕ) (f f' : MvPolynomial (Fin (T.pos i + 1) × Fin r) ℚ_[p]) :
    tieGam p ((LL.setTies T n).takeD (T.pos i + 1)) ρ (T.z i) (n i) f f' =
      (((((LL.setTies T n).takeD (T.pos i + 1)).deg (Fin.last (T.pos i)) + n i + r + T.z i - 1).choose
          (((LL.setTies T n).takeD (T.pos i + 1)).deg (Fin.last (T.pos i))) : ℕ) : ℚ_[p]) *
        fock p (T.phi p (LL.setTies T n) i (T.Ffull p (LL.setTies T n) i ρ (n i) f))
          (T.Ffull p (LL.setTies T n) i ρ (n i) f') /
        ((((n i - ((LL.setTies T n).takeD (T.pos i + 1)).total).factorial *
            ((LL.setTies T n).takeD (T.pos i + 1)).total.factorial : ℕ) : ℚ_[p]) *
          ∏ x, ((((LL.setTies T n).takeD (T.pos i + 1)).deg x).factorial : ℚ_[p])) := by sorry
