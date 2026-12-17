-- Prove2me | Theorems.hex_b7.hex_bc.Thm_GlobalTheory_CompanionTheory_MatchLinear_twOrb_lin
-- name    : GlobalTheory.CompanionTheory.MatchLinear.twOrb_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:48:59.420049+00:00
-- url     : https://prove2.me/theorems/b7bcf212-3213-5f6c-8194-fd8d8b8be30a
-- title:
--   Match Linear: tw Orb lin
-- statement:
--   The Match Linear construction uses the tw Orb lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AvgEqZeroOfInfiniteRange.lean#L46-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AvgEqZeroOfInfiniteRange.lean#L46-L88

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_65.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOrbitConjCompactModCentralizerUnitary
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnit
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_f3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgEqZeroOfInfiniteRange
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchLinear

theorem GlobalTheory.CompanionTheory.MatchLinear.twOrb_lin {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (θ : G →* G) (hθ : Continuous θ)
    (K : Subgroup G) (hK : IsCompact (K : Set G)) (y : G) {J : Type} [Fintype J] (a : J → ℂ) (g : J → G → ℂ)
    (hg : ∀ j, IsLocallyConstant (g j))
    (hfin : ∀ j, {q : DoubleCoset.Quotient (twCent θ y : Set G) (K : Set G) |
      ∃ k ∈ K, g j ((Quotient.out q * k)⁻¹ * y * θ (Quotient.out q * k)) ≠ 0}.Finite) :
    twOrb θ K y (fun z => ∑ j, a j * g j z) = ∑ j, a j * twOrb θ K y (g j) := by sorry
