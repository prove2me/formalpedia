-- Prove2me | Theorems.hex_54.hex_4c.Thm_PositivityTheory_Groth_phiL_main
-- name    : PositivityTheory.Groth.phiL_main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:00:20.036336+00:00
-- url     : https://prove2.me/theorems/544cd43e-800a-5953-b644-cc6849e634f7
-- title:
--   Groth: phi L main
-- statement:
--   The Groth construction uses the phi L main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/ClassProductIrreducibleApply.lean#L120-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/GrothendieckRingPolynomial/ClassProductIrreducibleApply.lean#L120-L204

import Mathlib
import Definitions.hex_7a.hex_fb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_SingleEqSmulSingle
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_87.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsClassificationOrderFreeEquivStatement
import Definitions.hex_9a.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsInterleaveSumStatement
import Definitions.hex_b9.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsInjectiveOfSocleStatement
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_4e.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassProductIrreducibleApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [Fact (Assoc k)] [Fact (Comm k)] [Fact (One k)]

theorem PositivityTheory.Groth.phiL_main (hk : Steps k) (h2 : UniTri) :
    ∃ Lseg : Segment k → IrrGL k, (∀ Δ, IsLSeg Δ (Lseg Δ).rep) ∧ Function.Bijective (phiOf Lseg) ∧
      (∀ (𝔫 : Multiset (Segment k)) (x : IrrGL k), IsL 𝔫 x.rep →
        ∃ p : MvPolynomial (Segment k) ℤ, phiOf Lseg p = toR (sg x) ∧
          ∀ s ∈ p.support, msupp (Finsupp.toMultiset s) = msupp 𝔫) ∧
      ∀ (h N : ℕ) (Γ : Fin h → Segment k) (hd : ∑ a, (Lseg (Γ a)).1 = N),
        phiOf Lseg (∏ a, MvPolynomial.X (Γ a)) = toR (cl0 (prodIrr (fun a => Lseg (Γ a)) hd)) := by sorry
