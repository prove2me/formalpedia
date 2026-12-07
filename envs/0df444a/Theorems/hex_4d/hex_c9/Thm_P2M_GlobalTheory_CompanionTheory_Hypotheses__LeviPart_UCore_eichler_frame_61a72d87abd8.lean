-- Prove2me | Theorems.hex_4d.hex_c9.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_eichler_frame_61a72d87abd8
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_eichler_frame_61a72d87abd8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:34:24.043617+00:00
-- url     : https://prove2.me/theorems/4dc9f5a2-7f3b-586f-a561-909b102fb5d2
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore eichler frame 61a72d87abd8: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore eichler frame 61a72d87abd8
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore eichler frame 61a72d87abd8 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore eichler frame 61a72d87abd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviDecompositionHermitianCentralizer.lean#L20-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviDecompositionHermitianCentralizer.lean#L20-L60

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_7c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDecompositionUnipotentLevi
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_3f.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_RealPtExHolds
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_05.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanUnitaryElementLiftStatement
import Definitions.hex_a2.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryElementPrescribedBlocksStatement
import Definitions.hex_ff.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExtendByZeroApplyOfNeStatement
import Definitions.hex_52.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsOrthogonalHermitianSubspaceStatement
import Definitions.hex_3f.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviDecompositionHermitianCentralizer
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_eichler_frame_61a72d87abd8 : ∀ {n m : ℕ} (ε : Fin n → Bool) (G Q : Matrix (Fin n) (Fin n) ℂ) (x y : Matrix (Fin n) (Fin m) ℂ) (A : Set (Fin m)),
    IsUnit Q → Qᴴ * Formalism.REAL.Jm ε * Q = G → xᴴ * G * x = 0 → xᴴ * G * y = 1 →
    ∃ (u : Matrix (Fin m) (Fin n) ℂ) (w : Matrix (Fin n) (Fin m) ℂ), (∀ i v, i ∉ A → u i v = 0) ∧
      (∀ v i, i ∉ A → w v i = 0) ∧ (∀ i j, j ∈ A → (u * x) i j = 0) ∧
      1 + x * u + w * xᴴ * G ∈ Formalism.QuantumDeterminants.UH G ∧
      ∀ v ∈ Submodule.span ℂ (Set.range (fun i : A => (Q * (1 + x * u + w * xᴴ * G)) *ᵥ fun j => x j i) ∪
          Set.range (fun i : A => (Q * (1 + x * u + w * xᴴ * G)) *ᵥ fun j => y j i)),
        Formalism.REAL.Jm ε *ᵥ v ∈ Submodule.span ℂ (Set.range (fun i : A => (Q * (1 + x * u + w * xᴴ * G)) *ᵥ fun j => x j i) ∪
          Set.range (fun i : A => (Q * (1 + x * u + w * xᴴ * G)) *ᵥ fun j => y j i)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«eichler_frame» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_eichler_frame_61a72d87abd8
