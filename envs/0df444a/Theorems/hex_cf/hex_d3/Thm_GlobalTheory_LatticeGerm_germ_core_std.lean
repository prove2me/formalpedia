-- Prove2me | Theorems.hex_cf.hex_d3.Thm_GlobalTheory_LatticeGerm_germ_core_std
-- name    : GlobalTheory.LatticeGerm.germ_core_std
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:58:18.758891+00:00
-- url     : https://prove2.me/theorems/cfd38ff8-b5d0-5eb8-a063-a201509e68c6
-- title:
--   Lattice Germ: germ core std
-- statement:
--   The Lattice Germ construction uses the germ core std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeSumOfCompactCoefficientPositivity.lean#L274-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeSumOfCompactCoefficientPositivity.lean#L274-L342

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_6d.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateBound
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_2c.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStep
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSumOfCompactCoefficientPositivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LatticeGerm
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem GlobalTheory.LatticeGerm.germ_core_std (m q : ℕ) (σh : Equiv.Perm (Fin q)) (dh : Fin q → ℂ) (hdh : ∀ i, dh i ≠ 0)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (Φ0 : G.Mat (q + (m + 1 + 1)) → V) (hΦ0 : PBJ.KCls Φ0)
    (K : Set ℂ) (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (ρ : ℂ → ℂ → ℝ) (R0 L : ℝ)
    (hρ : ∀ x D : ℂ, x ≠ 0 → D ∈ K →
      G.OmBlock U.betaU (m + 1) (U.PhiTop (p := q) (s := m + 1 + 1) U.betaU σh dh Φ0) x⁻¹ (x ^ (m + 1) * D) ≠ 0 →
      |ρ x D| ≤ R0 ∧ |ρ x D - 1| ≤ L * ‖x‖⁻¹ ^ (2 * (m + 1))) :
    ∃ C : ℝ, ∀ x : ℂ, x ≠ 0 → ∀ D ∈ K,
      ‖((‖x⁻¹‖ ^ ((m + 1) ^ 2) * ρ x D : ℝ) : ℂ) •
          G.OmBlock U.betaU (m + 1) (U.PhiTop (p := q) (s := m + 1 + 1) U.betaU σh dh Φ0) x⁻¹ (x ^ (m + 1) * D) -
        ((m : ℂ) + 2)⁻¹ • ∑ z ∈ G.rootSet (m + 2) ((-1) ^ (m + 2 + 1) * D),
          (((‖z‖ ^ ((m + 1) ^ 2) : ℝ) : ℂ) * G.psi U.betaU (((m : ℂ) + 2) * z * x)) •
            G.OmLong U.betaU (m + 1) (U.PhiTop (p := q) (s := m + 1 + 1) U.betaU σh dh Φ0) z‖ ≤ C * ‖x‖⁻¹ := by sorry
