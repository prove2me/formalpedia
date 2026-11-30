-- Prove2me | Theorems.hex_d6.hex_3c.Thm_GlobalTheory_CompanionTheory_Equi_indicator_box
-- name    : GlobalTheory.CompanionTheory.Equi.indicator_box
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:21:44.81694+00:00
-- url     : https://prove2.me/theorems/d63c4038-d63f-5273-9686-3907f4ead3d2
-- title:
--   Equi: indicator box
-- statement:
--   The Equi construction uses the indicator box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Equidistribution.lean#L100-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Equidistribution.lean#L100-L112

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_2b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCosetScaledRiemannSumStatement
import Definitions.hex_34.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximationStatement
import Definitions.hex_13.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCongruenceRefinementStatement
import Definitions.hex_86.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetEmptyPlacesLatticeStatement
import Definitions.hex_c0.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetUnitIdealIntegralStatement
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Equidistribution
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Equi
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.Equi.indicator_box {ι : Type} {A A' : Set (ι → F)} {v : HeightOneSpectrum (𝓞 F)} {k : ℕ} {c : ι → Fv F v}
    (h : ∀ x : ι → F, (x ∈ A ∧ ∀ i, algebraMap F (Fv F v) (x i) - c i ∈ ballV v k) ↔ x ∈ A') (f : (ι → F) → ℝ) :
    (A.indicator fun x => boxInd v k c (yV v x) * f x) = A'.indicator f := by sorry
