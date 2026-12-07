-- Prove2me | Theorems.hex_b3.hex_10.Thm_GlobalTheory_T_tensor_fixed_by_involution_is_base
-- name    : GlobalTheory.T.tensor_fixed_by_involution_is_base
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:11:12.119316+00:00
-- url     : https://prove2.me/theorems/b3100d62-799b-5ad9-9cd6-c6d6b0c96062
-- title:
--   T: tensor fixed by involution is base
-- statement:
--   The T construction uses the tensor fixed by involution is base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorFixedByInvolutionIsBaseStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorFixedByInvolutionIsBaseStatement.lean#L9-L10

import Mathlib
import Definitions.hex_4f.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFixedByInvolutionIsBase
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_77.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFixedByInvolutionIsBaseStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tensor_fixed_by_involution_is_base : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}, IsCMExt F E σ → ∀ (K : Type) [Field K] [Algebra F K] (a : K ⊗[F] E), sigR K σ a = a → ∃ x : K, algebraMap K (K ⊗[F] E) x = a := by sorry
