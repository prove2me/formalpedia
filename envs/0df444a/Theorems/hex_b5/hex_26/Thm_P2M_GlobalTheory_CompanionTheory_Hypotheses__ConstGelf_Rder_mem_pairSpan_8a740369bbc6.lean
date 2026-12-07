-- Prove2me | Theorems.hex_b5.hex_26.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_Rder_mem_pairSpan_8a740369bbc6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_Rder_mem_pairSpan_8a740369bbc6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:03:08.37064+00:00
-- url     : https://prove2.me/theorems/b526274c-1923-521a-8a52-560a4a740747
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Const Gelf Rder mem pair Span 8a740369bbc6: P2 M Global Theory Companion Theory Hypotheses  Const Gelf Rder mem pair Span 8a740369bbc6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Const Gelf Rder mem pair Span 8a740369bbc6 construction uses the P2 M Global Theory Companion Theory Hypotheses  Const Gelf Rder mem pair Span 8a740369bbc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermSmoothModerateGrowth.lean#L28-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermSmoothModerateGrowth.lean#L28-L49

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_09.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConstantTermParabolic
import Definitions.hex_42.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactStandardParabolicUnipotentRadicalWittFrStatement
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_4d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermSmoothModerateGrowth
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConstGelf
open MeasureTheory GlobalTheory.SiegelSet GlobalTheory.Mem.AutSpace GlobalTheory.SphSmooth
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_Rder_mem_pairSpan_8a740369bbc6 (hθ : IsInfFam θ) {φ c : GA D V → ℂ} (hφ : φ ∈ SmFun θ V) (hc : c ∈ SmFun θ V) {τ : D.what₂.Tau}
    {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) {p : (GA D V → ℂ) × (GA D V → ℂ)}
    (hp : p ∈ pairSpan V φ c) : (Rder θ V τ X p.1, Rder θ V τ X p.2) ∈ pairSpan V φ c := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConstGelf».«Rder_mem_pairSpan» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_Rder_mem_pairSpan_8a740369bbc6
