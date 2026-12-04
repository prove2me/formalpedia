-- Prove2me | Theorems.hex_af.hex_08.Thm_UpperTheory_exists_frobenius_equivariant_localBasis_coordinates
-- name    : UpperTheory.exists_frobenius_equivariant_localBasis_coordinates
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:28:04.612693+00:00
-- url     : https://prove2.me/theorems/af08b33c-9338-56f4-8e25-25cc8eb9760a
-- title:
--   Upper Theory: exists frobenius equivariant local Basis coordinates
-- statement:
--   The Upper Theory construction uses the exists frobenius equivariant local Basis coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/ExistsFrobeniusEquivariantLocalBasisCoordinates.lean#L580-L601
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/ExistsFrobeniusEquivariantLocalBasisCoordinates.lean#L580-L601

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_92.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SingleLetterBiextensionRelation
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_2e.hex_59.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_TransportFirstLevel
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Definitions.hex_71.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfValuationLeOne
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective
import Definitions.hex_d1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeOfLiesOver
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsKurFrobTauEmbPosPl
import Definitions.hex_00.hex_dc.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsFrobeniusEquivariantLocalBasisCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open UpperTheory.LocalBasisConjugationRank

theorem UpperTheory.exists_frobenius_equivariant_localBasis_coordinates :
    ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p), UnrOK (MaximalUnramifiedExtension p) p σ → (IsResidueClassZero D p ∨ IsSg D p) →
        ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
        (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E),
        admitted D N N' L L' → StdBases D lam L P → StdBases D lam L' P' →
        ∀ (r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), LocBasis D p (YYl D L L') b → TaylorLogMetric.Orthonormal D b →
        ∃ g h : Bool × HH D → Fin N → Fin N' → Fin r → MaximalUnramifiedExtension p,
          (∀ z a b₀ i, σ (g z a b₀ i) = h (posPl D p z 1) a b₀ i) ∧ (∀ w a b₀ i, σ (h w a b₀ i) = g (posPl D p w 1) a b₀ i) ∧
          (∀ w z a b₀ a₁ b₁, ∑ i, h w a b₀ i * g z a₁ b₁ i = if w = z ∧ a = a₁ ∧ b₀ = b₁ then 1 else 0) ∧
          (∀ z a b₀ i, ‖g z a b₀ i‖ ≤ 1) ∧
          ∀ (k : D.what₂.Tau × Fin N' × Fin N) (z : Bool × HH D) (a : Fin N) (b₀ : Fin N'),
            ∑ i, lamC lam (embT D k.1 (b i k.2.1 k.2.2)) * ((g z a b₀ i : MaximalUnramifiedExtension p) : ℂ_[p]) =
              chgB D lam P P' k ((0 : ZMod 1), (tauPl D z, a, b₀)) := by sorry
