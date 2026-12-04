-- Prove2me | Theorems.hex_7c.hex_e6.Thm_GlobalTheory_CompanionTheory_Dblock_CentreManyBlocks_monic_of_shifted_prod
-- name    : GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks.monic_of_shifted_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:05:32.439983+00:00
-- url     : https://prove2.me/theorems/7ce665a1-1df4-5ce6-9399-797524fc5322
-- title:
--   Centre Many Blocks: monic of shifted prod
-- statement:
--   The Centre Many Blocks construction uses the monic of shifted prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/GlRelationsDerivativePreserved.lean#L43-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/GlRelationsDerivativePreserved.lean#L43-L122

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_f9.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliPolynomialCoefficientsIdeal
import Definitions.hex_4b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDeterminantPolynomialCoefficients
import Definitions.hex_fb.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliOperatorsCommute
import Definitions.hex_e4.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliLeviFactorizationSum
import Definitions.hex_66.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GlRelationsDerivativePreserved
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks
open GlobalTheory.CompanionTheory.Dblock.CentreBlocks

theorem GlobalTheory.CompanionTheory.Dblock.CentreManyBlocks.monic_of_shifted_prod {V : Type} [AddCommGroup V] [Module ℂ V] {c : ℕ} (d : Fin c → ℕ)
    (R : Fin c → ℂ → Module.End ℂ V) (a : Fin c → ℕ → Module.End ℂ V)
    (I : Submodule ℂ V) (W₀ : Set V) (sh : Fin c → ℂ)
    (hcomm : ∀ i j u v, Commute (R i u) (R j v))
    (hI : ∀ i u, ∀ F ∈ I, R i u F ∈ I)
    (ha1 : ∀ i, a i (d i) = 1)
    (haspan : ∀ i k, a i k ∈ Submodule.span ℂ (Set.range (R i)))
    (hform : ∀ i u, R i u = ∑ k ∈ Finset.range (d i + 1), u ^ k • a i k)
    (hB : ∀ u : ℂ, ∃ s : ℂ, ∀ F ∈ W₀,
      (List.ofFn fun i => R i (u + sh i)).prod F - s • F ∈ I) :
    ∀ i w, ∃ q : ℂ[X], q.Monic ∧ ∀ F ∈ W₀, aeval (R i w) q F ∈ I := by sorry
