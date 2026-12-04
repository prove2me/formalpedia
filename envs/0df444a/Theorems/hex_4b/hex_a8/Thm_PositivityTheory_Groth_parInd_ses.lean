-- Prove2me | Theorems.hex_4b.hex_a8.Thm_PositivityTheory_Groth_parInd_ses
-- name    : PositivityTheory.Groth.parInd_ses
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:39:31.815551+00:00
-- url     : https://prove2.me/theorems/4ba8668d-a203-5cc6-93ea-881611e0b22c
-- title:
--   Groth: par Ind ses
-- statement:
--   The Groth construction uses the par Ind ses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/ClassProductIrreducibleLeft.lean#L204-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/ClassProductIrreducibleLeft.lean#L204-L219

import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_d7.hex_65.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}

theorem PositivityTheory.Groth.parInd_ses {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)]
    [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n] (e : (Σ a, m a) ≃ n) {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]
    {ξ : Representation ℂ (Levi k m) A} {η : Representation ℂ (Levi k m) B} {ζ : Representation ℂ (Levi k m) C}
    (i : ξ.IntertwiningMap η) (q : η.IntertwiningMap ζ) (hi : Function.Injective i)
    (hq : Function.Surjective q) (he : Function.Exact i q) (hη : IsSmooth η) :
    Function.Injective (parIndMap e i) ∧ Function.Surjective (parIndMap e q) ∧
      Function.Exact (parIndMap e i) (parIndMap e q) := by sorry
