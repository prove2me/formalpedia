-- Prove2me | Theorems.hex_bc.hex_0d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnipCrit_mulVec_sub_mem_ec5990241e9e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnipCrit_mulVec_sub_mem_ec5990241e9e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:13.124405+00:00
-- url     : https://prove2.me/theorems/bc0d7328-fc94-5df5-81e1-c180b8b9b83b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unip Crit mul Vec sub mem ec5990241e9e: P2 M Global Theory Companion Theory Hypotheses  Unip Crit mul Vec sub mem ec5990241e9e
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unip Crit mul Vec sub mem ec5990241e9e construction uses the P2 M Global Theory Companion Theory Hypotheses  Unip Crit mul Vec sub mem ec5990241e9e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanUnitaryElementLift.lean#L36-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchimedeanUnitaryElementLift.lean#L36-L45

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_7c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDecompositionUnipotentLevi
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_3f.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_RealPtExHolds
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompInfRTensorInlA
import Definitions.hex_f0.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanUnitaryElementLift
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnipCrit
variable {A : Type} [CommRing A] {n m : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnipCrit_mulVec_sub_mem_ec5990241e9e (C : Matrix (Fin n) (Fin m) A) (D : Matrix (Fin m) (Fin n) A) (U : Matrix (Fin m) (Fin n) A)
    (W : Matrix (Fin n) (Fin m) A) (I : Set (Fin m)) (hU : ∀ i v, i ∉ I → U i v = 0) {y : Fin n → A}
    (hy : W *ᵥ (D *ᵥ y) = 0) : (1 + C * U + W * D) *ᵥ y - y ∈ Submodule.span A ((fun i => Cᵀ i) '' I) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnipCrit».«mulVec_sub_mem» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnipCrit_mulVec_sub_mem_ec5990241e9e
