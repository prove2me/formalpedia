-- Prove2me | Theorems.hex_6f.hex_01.Thm_GlobalTheory_CompanionTheory_SiegelFrame_rat_iff
-- name    : GlobalTheory.CompanionTheory.SiegelFrame.rat_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:57:04.50469+00:00
-- url     : https://prove2.me/theorems/6f012c43-836a-5e69-a702-e68176b5ead4
-- title:
--   Siegel Frame: rat iff
-- statement:
--   The Siegel Frame construction uses the rat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinMultiplicativity.lean#L152-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinMultiplicativity.lean#L152-L168

import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergent
import Definitions.hex_d7.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousDerivFamily
import Definitions.hex_8e.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteKTypeDecompositionStatement
import Definitions.hex_ea.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactFrameEquivStatement
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicIffFrameParabolicStatement
import Definitions.hex_59.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDetParabolicFrameStatement
import Definitions.hex_9b.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinMultiplicativity
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelFrame
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}

theorem GlobalTheory.CompanionTheory.SiegelFrame.rat_iff (χ : Chr F E) (ε : ℤˣ) (b : GL (Fin n ⊕ Fin n) E)
    (hb : b.1ᵀ * dbl Y.J * b.1.map σ = Matrix.fromBlocks 0 1 (((ε : ℤ) : E) • 1) 0) (x : G2 σ Y) :
    x ∈ rat2 σ Y ↔ frameEquiv χ ε b hb x ∈ (adCM σ χ).uΓ ε (Fin n) := by sorry
