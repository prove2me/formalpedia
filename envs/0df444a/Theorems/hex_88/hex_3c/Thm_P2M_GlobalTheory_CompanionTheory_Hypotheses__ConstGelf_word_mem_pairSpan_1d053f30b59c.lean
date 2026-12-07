-- Prove2me | Theorems.hex_88.hex_3c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_word_mem_pairSpan_1d053f30b59c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_word_mem_pairSpan_1d053f30b59c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:09.984521+00:00
-- url     : https://prove2.me/theorems/883c398d-0319-596f-95eb-fbaebd871dfc
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Const Gelf word mem pair Span 1d053f30b59c: P2 M Global Theory Companion Theory Hypotheses  Const Gelf word mem pair Span 1d053f30b59c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Const Gelf word mem pair Span 1d053f30b59c construction uses the P2 M Global Theory Companion Theory Hypotheses  Const Gelf word mem pair Span 1d053f30b59c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermSmoothModerateGrowth.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermSmoothModerateGrowth.lean#L58-L65

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_09.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConstantTermParabolic
import Definitions.hex_42.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactStandardParabolicUnipotentRadicalWittFrStatement
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_4d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermSmoothModerateGrowth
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_word_mem_pairSpan_1d053f30b59c (hθ : IsInfFam θ) {φ c : GA D V → ℂ} (hφ : φ ∈ SmFun θ V) (hc : c ∈ SmFun θ V) (τ : D.what₂.Tau)
    (L : List ((GA D V → ℂ) → GA D V → ℂ)) (hL : ∀ A ∈ L, ∃ Z, A = RderC θ V τ Z) :
    (L.foldr (fun f acc => f acc) φ, L.foldr (fun f acc => f acc) c) ∈ pairSpan V φ c := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConstGelf».«word_mem_pairSpan» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstGelf_word_mem_pairSpan_1d053f30b59c
