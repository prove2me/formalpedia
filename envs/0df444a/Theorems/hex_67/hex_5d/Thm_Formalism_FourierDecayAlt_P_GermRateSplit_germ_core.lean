-- Prove2me | Theorems.hex_67.hex_5d.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_germ_core
-- name    : Formalism.FourierDecayAlt.P.GermRateSplit.germ_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:18:26.024458+00:00
-- url     : https://prove2.me/theorems/675d19e9-1bd4-5171-85fe-d805aa0940b6
-- title:
--   Germ Rate Split: germ core
-- statement:
--   The Germ Rate Split construction uses the germ core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsCompactRoots.lean#L30-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsCompactRoots.lean#L30-L261

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_b8.hex_cc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactRoots
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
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

theorem Formalism.FourierDecayAlt.P.GermRateSplit.germ_core (m p : ℕ) (σh : Equiv.Perm (Fin p)) (dh : Fin p → ℂ) (hdh : ∀ i, dh i ≠ 0)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (Φ0 : G.Mat (p + (m + 1 + 1)) → V) (hΦ0 : PBJ.KCls Φ0)
    (l1 l2 : ℂ) (hl1 : l1 ≠ 0) (hl : l2 ^ (m + 2) = (-1) ^ (m + 3) * l1 ^ (m + 1))
    (βL : ℝ) (hψ : ∀ w : ℂ, G.psi U.betaU (l2 / l1 * w) = conj (G.psi (βL : ℂ) w))
    (K : Set ℂ) (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (ρ : ℂ → ℂ → ℝ) (R0 L : ℝ)
    (hρ : ∀ x D : ℂ, x ≠ 0 → D ∈ K →
      G.OmBlock U.betaU (m + 1) (U.PhiTop (p := p) (s := m + 1 + 1) U.betaU σh dh Φ0) (l1 * x⁻¹) (x ^ (m + 1) * D) ≠ 0 →
      |ρ x D| ≤ R0 ∧ |ρ x D - 1| ≤ L * ‖x‖⁻¹ ^ (2 * (m + 1))) :
    ∃ C : ℝ, ∀ x : ℂ, x ≠ 0 → ∀ D ∈ K,
      ‖((‖l1 * x⁻¹‖ ^ ((m + 1) ^ 2) * ρ x D : ℝ) : ℂ) •
          G.OmBlock U.betaU (m + 1) (U.PhiTop (p := p) (s := m + 1 + 1) U.betaU σh dh Φ0) (l1 * x⁻¹) (x ^ (m + 1) * D) -
        ((m : ℂ) + 2)⁻¹ • ∑ z ∈ G.rootSet (m + 2) D,
          (((‖l2 * z‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) * conj (G.psi (βL : ℂ) (((m : ℂ) + 2) * z * x))) •
            G.OmLong U.betaU (m + 1) (U.PhiTop (p := p) (s := m + 1 + 1) U.betaU σh dh Φ0) (l2 * z)‖ ≤ C * ‖x‖⁻¹ := by sorry
