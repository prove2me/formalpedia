-- Prove2me | Theorems.hex_98.hex_d6.Thm_MIPRE_Introspection_TypedExtraction_exists_strategy_of_terminal_invariants
-- name    : MIPRE.Introspection.TypedExtraction.exists_strategy_of_terminal_invariants
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T06:10:50.311809+00:00
-- url     : https://prove2.me/theorems/98d6a9e4-3ff4-44bf-a6e0-7ecb7745af25
-- title:
--   Both concrete terminal invariants construct an ordinary-answer original strategy
-- statement:
--   A statement of the module `MIPRE.Foundations.Introspection.TerminalOptionExtraction` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Extracting ordinary answers from terminal option-valued measurements. The adaptive invariant retains malformed answers as `none`. Mapping this outcome to a fixed valid answer preserves projectivity and cannot decrease the accepted mass of the original predicate. Applied to both concrete terminal invariants, this constructs an original-game strategy directly from the actual typed game, with no zero-malformed-mass assumption.
--
--   Both concrete terminal invariants construct an ordinary-answer original
--   strategy. Completing malformed outcomes costs no additional failure.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.Introspection
--   open Finset Matrix Classical
--   open scoped Kronecker
--   variable {PauliType PauliAnswer F ι κ A H K : Type*}
--
--   theorem MIPRE.Introspection.TypedExtraction.exists_strategy_of_terminal_invariants
--       (E : PauliType → PauliType → Bool) (X Z : PauliType)
--       (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
--       (hL : ∀ w, (L w).ExactlyOn univ)
--       (projectPauli : PauliAnswer → ι → F)
--       (D : (ι → F) → (ι → F) → A → A → Bool)
--       (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
--         PauliAnswer → PauliAnswer → Bool)
--       (G : Game (ι → F) (ι → F) A A)
--       (hμ : ∀ x y, G.μ x y = CL.clDist (L false).eval (L true).eval x y)
--       (hD : G.D = D) (ξ : H × K → ℂ) (hξ : star ξ ⬝ᵥ ξ = 1)
--       (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
--         POVM (ParsedAnswer (ι → F) A PauliAnswer) ((ι → F) × H))
--       (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
--         POVM (ParsedAnswer (ι → F) A PauliAnswer) ((ι → F) × K))
--       (IA : IntroPrefixInvariant (L false) ℓ
--         ((MA (QuestionType.introspect false, 0)).map TypedEstimates.introspectPair))
--       (IB : IntroPrefixInvariant (L true) ℓ
--         ((MB (QuestionType.introspect true, 0)).map TypedEstimates.introspectPair))
--       {ε : ℝ} (hfail :
--         1 - povmValue (TypedEstimates.parsedGame E X Z P L projectPauli D DP)
--           (registerState (ι → F) ξ) MA MB ≤ ε) :
--       ∃ S : TensorProductStrategy G,
--         S.dA = Fintype.card H ∧ S.dB = Fintype.card K ∧
--           1 - (TypeGraph.edges E X Z ℓ).card * ε ≤ S.value
--   ```
--
--   **Formalization Note** `MIPRE.Introspection.TypedExtraction.exists_strategy_of_terminal_invariants` is declared in `MIPRE/Foundations/Introspection/TerminalOptionExtraction.lean`, lines 176–235. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Introspection/TerminalOptionExtraction.lean#L176-L235; blueprint lem:intro-terminal-option-extraction

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_dd.hex_51.Def_MIPRE_Foundations_PerfectStrategy
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_26.hex_fb.Def_MIPRE_Foundations_CrossConsistency_B
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_8b.hex_2e.Def_MIPRE_Foundations_Expanded
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
import Definitions.hex_19.hex_15.Def_MIPRE_Foundations_Weyl
import Definitions.hex_20.hex_9a.Def_MIPRE_Foundations_Parseval
import Definitions.hex_c6.hex_1c.Def_MIPRE_Foundations_Linearity
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_a6.hex_42.Def_MIPRE_Foundations_Pasting
import Definitions.hex_0d.hex_25.Def_MIPRE_Foundations_POVMMix
import Definitions.hex_e8.hex_5c.Def_MIPRE_Foundations_POVMMix_B
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_98.hex_c7.Def_MIPRE_Foundations_RegisterReindex
import Definitions.hex_eb.hex_bf.Def_MIPRE_Foundations_RegisterReindex_B
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw
import Definitions.hex_18.hex_17.Def_MIPRE_Foundations_SampledGame
import Definitions.hex_05.hex_e0.Def_MIPRE_Foundations_CL_DetypingGame
import Definitions.hex_bd.hex_3a.Def_MIPRE_Foundations_StrategyDilation
import Definitions.hex_2f.hex_4a.Def_MIPRE_Foundations_WeylEPR
import Definitions.hex_9a.hex_ac.Def_MIPRE_Foundations_Introspection_Types
import Definitions.hex_07.hex_59.Def_MIPRE_Foundations_Introspection_SamplingPrefix
import Definitions.hex_3b.hex_f7.Def_MIPRE_Foundations_Introspection_TwirlDistance
import Definitions.hex_c3.hex_dc.Def_MIPRE_Foundations_Introspection_LinearMeasurement
import Definitions.hex_a9.hex_84.Def_MIPRE_Foundations_Introspection_CommutatorParseval
import Definitions.hex_8c.hex_83.Def_MIPRE_Foundations_Introspection_BlockTwirl
import Definitions.hex_96.hex_68.Def_MIPRE_Foundations_Introspection_BlockPOVM
import Definitions.hex_c9.hex_dd.Def_MIPRE_Foundations_Introspection_EPR
import Definitions.hex_d3.hex_09.Def_MIPRE_Foundations_Introspection_BlockRetention
import Definitions.hex_fc.hex_53.Def_MIPRE_Foundations_Introspection_PauliMixing
import Definitions.hex_df.hex_2a.Def_MIPRE_Foundations_Introspection_RegisterTransport
import Definitions.hex_9e.hex_b8.Def_MIPRE_Foundations_Introspection_RegisterEPR
import Definitions.hex_d7.hex_eb.Def_MIPRE_Foundations_Introspection_RegisterMixing
import Definitions.hex_b1.hex_fc.Def_MIPRE_Foundations_Introspection_RegisterCoordinates
import Definitions.hex_a1.hex_30.Def_MIPRE_Foundations_Introspection_AuxiliaryChecks
import Definitions.hex_c1.hex_77.Def_MIPRE_Foundations_Introspection_TypedPredicate
import Definitions.hex_ee.hex_c9.Def_MIPRE_Foundations_Introspection_Readout
import Definitions.hex_34.hex_51.Def_MIPRE_Foundations_Introspection_FinalExtraction
import Definitions.hex_24.hex_34.Def_MIPRE_Foundations_Introspection_TypeGraph
import Definitions.hex_e2.hex_cd.Def_MIPRE_Foundations_Introspection_HonestCore
import Definitions.hex_72.hex_08.Def_MIPRE_Foundations_Introspection_ConditionalNormalizer
import Definitions.hex_9f.hex_0a.Def_MIPRE_Foundations_Introspection_HonestFirstHide
import Definitions.hex_49.hex_61.Def_MIPRE_Foundations_Introspection_HonestAdaptive
import Definitions.hex_1e.hex_9b.Def_MIPRE_Foundations_Introspection_HonestRead
import Definitions.hex_92.hex_c7.Def_MIPRE_Foundations_Introspection_HonestXCoordinates
import Definitions.hex_34.hex_d5.Def_MIPRE_Foundations_Introspection_HonestHidingStep
import Definitions.hex_9c.hex_6e.Def_MIPRE_Foundations_Introspection_HonestHiding
import Definitions.hex_56.hex_31.Def_MIPRE_Foundations_Introspection_HonestLabelSupport
import Definitions.hex_1b.hex_eb.Def_MIPRE_Foundations_Introspection_TypedPresentation
import Definitions.hex_d1.hex_59.Def_MIPRE_Foundations_Introspection_TypedEstimates
import Definitions.hex_3d.hex_9f.Def_MIPRE_Foundations_Introspection_HidingRigidity
import Definitions.hex_30.hex_7a.Def_MIPRE_Foundations_Introspection_HonestHidingChecks
import Definitions.hex_c0.hex_ee.Def_MIPRE_Foundations_Introspection_HonestHidingAcceptance
import Definitions.hex_89.hex_84.Def_MIPRE_Foundations_Introspection_HidingMaps
import Definitions.hex_3e.hex_f1.Def_MIPRE_Foundations_Introspection_ConditionalNormalizerIdeal
import Definitions.hex_e7.hex_72.Def_MIPRE_Foundations_Introspection_AdaptivePrefixFactor
import Definitions.hex_f0.hex_9e.Def_MIPRE_Foundations_Introspection_TypedPrefixChain
import Definitions.hex_d4.hex_77.Def_MIPRE_Foundations_Introspection_ReadChainMaps
import Definitions.hex_fc.hex_5c.Def_MIPRE_Foundations_Introspection_AdaptiveResidual
import Definitions.hex_69.hex_6b.Def_MIPRE_Foundations_Introspection_HonestPauliRegister
import Definitions.hex_01.hex_d9.Def_MIPRE_Foundations_Swap
import Definitions.hex_57.hex_42.Def_MIPRE_Foundations_Introspection_ValueStability
import Definitions.hex_1c.hex_4b.Def_MIPRE_Foundations_Introspection_PrefixLaw
import Definitions.hex_29.hex_cb.Def_MIPRE_Foundations_Introspection_PrefixConditioning
import Definitions.hex_30.hex_5a.Def_MIPRE_Foundations_Introspection_AmbientMixing
import Definitions.hex_f9.hex_9a.Def_MIPRE_Foundations_Introspection_AdaptivePrefixMixing
import Definitions.hex_1b.hex_f6.Def_MIPRE_Foundations_Introspection_AdaptiveInitialInvariant
import Definitions.hex_8c.hex_29.Def_MIPRE_Foundations_Introspection_AnswerRefinement
import Definitions.hex_89.hex_1c.Def_MIPRE_Foundations_Introspection_AdaptiveZFactor
import Definitions.hex_62.hex_a4.Def_MIPRE_Foundations_Introspection_PauliAuxEstimates
import Definitions.hex_52.hex_b1.Def_MIPRE_Foundations_Introspection_SamplingRegister
import Definitions.hex_ef.hex_86.Def_MIPRE_Foundations_Introspection_AdaptivePrefixAdvance
import Definitions.hex_37.hex_f4.Def_MIPRE_Foundations_Introspection_HidingInductionDilation
import Definitions.hex_f7.hex_ba.Def_MIPRE_Foundations_Introspection_StrategyReplacement
import Definitions.hex_8a.hex_30.Def_MIPRE_Foundations_Introspection_StrategyReplacementRegister
import Definitions.hex_35.hex_ce.Def_MIPRE_Foundations_Introspection_AdaptiveDilationTransport
import Definitions.hex_6c.hex_1f.Def_MIPRE_Foundations_Introspection_AdaptivePrefixReplacement
import Definitions.hex_66.hex_ab.Def_MIPRE_Foundations_Introspection_AdaptiveAnswerRefinement
import Definitions.hex_c3.hex_fa.Def_MIPRE_Foundations_Introspection_AdaptiveAnswerDecode
import Definitions.hex_37.hex_f7.Def_MIPRE_Foundations_Introspection_AdaptiveNextFactor
import Definitions.hex_81.hex_9a.Def_MIPRE_Foundations_Introspection_AdaptiveNextInvariant
import Definitions.hex_b0.hex_d3.Def_MIPRE_Foundations_Introspection_AdaptiveNextStrategy
import Definitions.hex_ca.hex_6d.Def_MIPRE_Foundations_Introspection_HidingInduction
import Definitions.hex_f7.hex_ae.Def_MIPRE_Foundations_Introspection_HidingBaseOperators
import Definitions.hex_05.hex_00.Def_MIPRE_Foundations_Introspection_ProductStageZTests
import Definitions.hex_46.hex_a9.Def_MIPRE_Foundations_Introspection_IntrospectCanonicalization
import Definitions.hex_64.hex_bf.Def_MIPRE_Foundations_Introspection_AdaptiveDecodedInvariant
import Definitions.hex_cd.hex_be.Def_MIPRE_Foundations_Introspection_AdaptiveInductionInvariant
import Definitions.hex_69.hex_34.Def_MIPRE_Foundations_Introspection_AdaptiveTerminalInvariant
import Definitions.hex_59.hex_3f.Def_MIPRE_Foundations_Introspection_TerminalOptionExtraction

open MIPRE
open MIPRE.Introspection
open Finset Matrix Classical
open scoped Kronecker
set_option linter.unusedSectionVars false
variable {PauliType PauliAnswer F ι κ A H K : Type*}
  [Fintype PauliType] [DecidableEq PauliType]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype PauliAnswer]
  [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] {ℓ : ℕ}

theorem MIPRE.Introspection.TypedExtraction.exists_strategy_of_terminal_invariants
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (hL : ∀ w, (L w).ExactlyOn univ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (G : Game (ι → F) (ι → F) A A)
    (hμ : ∀ x y, G.μ x y = CL.clDist (L false).eval (L true).eval x y)
    (hD : G.D = D) (ξ : H × K → ℂ) (hξ : star ξ ⬝ᵥ ξ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVM (ParsedAnswer (ι → F) A PauliAnswer) ((ι → F) × H))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVM (ParsedAnswer (ι → F) A PauliAnswer) ((ι → F) × K))
    (IA : IntroPrefixInvariant (L false) ℓ
      ((MA (QuestionType.introspect false, 0)).map TypedEstimates.introspectPair))
    (IB : IntroPrefixInvariant (L true) ℓ
      ((MB (QuestionType.introspect true, 0)).map TypedEstimates.introspectPair))
    {ε : ℝ} (hfail :
      1 - povmValue (TypedEstimates.parsedGame E X Z P L projectPauli D DP)
        (registerState (ι → F) ξ) MA MB ≤ ε) :
    ∃ S : TensorProductStrategy G,
      S.dA = Fintype.card H ∧ S.dB = Fintype.card K ∧
        1 - (TypeGraph.edges E X Z ℓ).card * ε ≤ S.value := by sorry
