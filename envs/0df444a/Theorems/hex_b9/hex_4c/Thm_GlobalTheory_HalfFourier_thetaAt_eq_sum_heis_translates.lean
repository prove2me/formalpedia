-- Prove2me | Theorems.hex_b9.hex_4c.Thm_GlobalTheory_HalfFourier_thetaAt_eq_sum_heis_translates
-- name    : GlobalTheory.HalfFourier.thetaAt_eq_sum_heis_translates
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T17:00:54.22359+00:00
-- url     : https://prove2.me/theorems/b94cee61-ad40-59a1-913b-5152064e3d89
-- title:
--   Half Fourier: theta At eq sum heis translates
-- statement:
--   The Half Fourier construction uses the theta At eq sum heis translates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaFourierSumEqSumHeisenbergTranslates.lean#L20-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaFourierSumEqSumHeisenbergTranslates.lean#L20-L57

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_fb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianReadingFiniteRationalHeisenbergTranslateStatement
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOperatorFinitePartLatticeVacuumSign
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_0f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFourierSumEqSumHeisenbergTranslates
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HalfFourier

theorem GlobalTheory.HalfFourier.thetaAt_eq_sum_heis_translates : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (e : AE D) (Λ : AddSubgroup (WO S T)) (f₀ Φ f : WO S T → ℂ) (ι : Type) (s : Finset ι) (K : ι → ℂ) (xs ys : ι → WO S T) (k : ℕ), 0 < k → IsThetaAt ψ (symplO S T) (heisO ψ S T) e Λ 1 f₀ Φ f → (∀ i ∈ s, IsHalf e (xs i)) → (∀ i ∈ s, IsHalf (cA D e) (ys i)) → (∀ i ∈ s, ∀ u ∈ Λ, ψ (symplO S T (k • u) (ys i)) = 1) → (∀ t, Φ t = ∑ i ∈ s, K i * (ψ (symplO S T (t + xs i) (ys i)) * halfInd e Λ (t + xs i))) → f = ∑ i ∈ s, K i • heisO ψ S T (xs i) (heisO ψ S T (ys i) f₀) := by sorry
