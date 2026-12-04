-- Prove2me | Theorems.hex_84.hex_c7.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_vec_om
-- name    : Formalism.FourierDecayAlt.P.GermRateSplit.vec_om
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:35:14.603547+00:00
-- url     : https://prove2.me/theorems/84c7bcf5-7632-5c2c-97b8-87e72dc7910a
-- title:
--   Germ Rate Split: vec om
-- statement:
--   The Germ Rate Split construction uses the vec om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneSubPowLe.lean#L30-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneSubPowLe.lean#L30-L92

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
import Definitions.hex_5e.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneSubPowLe
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem Formalism.FourierDecayAlt.P.GermRateSplit.vec_om {n : ℕ} (vec : C.LPt → V) (Φ0 : G.Mat n → V) (hΦ0 : PBJ.KCls Φ0)
    (hV : ∀ (a : C.LPt) (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ), D.IsLocPt a n → U.hMat σ d = D.ptMatN a n →
      vec a = U.PhiTop (p := n) (s := 0) U.betaU σ d Φ0 fun x => x.elim0)
    (H : C.LPt) (hH : ∀ b ∈ H, 1 ≤ b.1 ∧ b.2 ≠ 0) (m : ℕ) (hn : D.ptSize H + (m + 1 + 1) = n) :
    ∃ (σh : Equiv.Perm (Fin (D.ptSize H))) (dh : Fin (D.ptSize H) → ℂ) (Ψ0 : G.Mat (D.ptSize H + (m + 1 + 1)) → V),
      (∀ i, dh i ≠ 0) ∧ PBJ.KCls Ψ0 ∧
      (∀ t c : ℂ, t ≠ 0 → c ≠ 0 → vec (H ++ [(m + 1, t), (1, c)]) =
        (((qU ^ ((m + 1) + (Fintype.card (G.UT (m + 1)) + (m + 1))))⁻¹ : ℝ) : ℂ) •
          G.OmBlock U.betaU (m + 1) (U.PhiTop (p := D.ptSize H) (s := m + 1 + 1) U.betaU σh dh Ψ0) t c) ∧
      (∀ z : ℂ, z ≠ 0 → vec (H ++ [(m + 1 + 1, z)]) =
        (((qU ^ Fintype.card (G.UT (m + 1 + 1)))⁻¹ : ℝ) : ℂ) •
          G.OmLong U.betaU (m + 1) (U.PhiTop (p := D.ptSize H) (s := m + 1 + 1) U.betaU σh dh Ψ0) z) := by sorry
