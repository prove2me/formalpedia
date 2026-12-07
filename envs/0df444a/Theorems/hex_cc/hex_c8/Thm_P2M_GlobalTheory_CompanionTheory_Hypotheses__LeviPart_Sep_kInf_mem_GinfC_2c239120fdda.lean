-- Prove2me | Theorems.hex_cc.hex_c8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Sep_kInf_mem_GinfC_2c239120fdda
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Sep_kInf_mem_GinfC_2c239120fdda
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:08:07.828433+00:00
-- url     : https://prove2.me/theorems/ccc89020-328a-571c-905c-bd079d44360f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Sep k Inf mem Ginf C 2c239120fdda: P2 M Global Theory Companion Theory Hypotheses  Levi Part Sep k Inf mem Ginf C 2c239120fdda
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Sep k Inf mem Ginf C 2c239120fdda construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Sep k Inf mem Ginf C 2c239120fdda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviPartsCommute.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviPartsCommute.lean#L36-L41

import Mathlib
import Definitions.hex_8e.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsKInfEqMul
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_4e.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryAdelicIwasawaCompactStatement
import Definitions.hex_17.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MinimalParabolicUnipotentLeviDecompStatement
import Definitions.hex_c1.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicBlockEmbeddingCompactStatement
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_37.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EvaluationMap
import Definitions.hex_b0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviPartsCommute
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
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Sep
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.KInf GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
open scoped Pointwise

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Sep_kInf_mem_GinfC_2c239120fdda {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} (hθ : IsInfFam θ) {V : HSp D}
    {ε : D.what₂.Tau → Fin V.rank → Bool} {fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ} (hfr : IsFrameFam V ε fr)
    (κ : ∀ τ, Formalism.REAL.KG (ε τ)) : kInf θ V ε fr κ ∈ GinfC V := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Sep».«kInf_mem_GinfC» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Sep_kInf_mem_GinfC_2c239120fdda
