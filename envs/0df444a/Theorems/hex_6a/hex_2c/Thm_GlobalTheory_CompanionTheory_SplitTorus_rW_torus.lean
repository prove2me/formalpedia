-- Prove2me | Theorems.hex_6a.hex_2c.Thm_GlobalTheory_CompanionTheory_SplitTorus_rW_torus
-- name    : GlobalTheory.CompanionTheory.SplitTorus.rW_torus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:48:46.09265+00:00
-- url     : https://prove2.me/theorems/6a2c3d64-655d-58c0-82c3-76def33ac58b
-- title:
--   Split Torus: r W torus
-- statement:
--   The Split Torus construction uses the r W torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilActionTorusEquivariant.lean#L44-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilActionTorusEquivariant.lean#L44-L63

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_11.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariant
import Theorems.hex_8b.hex_27.Thm_GlobalTheory_CompanionTheory_SplitGauss_trace_swap
import Theorems.hex_2f.hex_61.Thm_GlobalTheory_CompanionTheory_WeilSplit_norm_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTorus
open Ad3.K.GL2LocalData
open GlobalTheory.CompanionTheory.WeilSplit (norm_pair)
open GlobalTheory.CompanionTheory.SplitGauss (trace_swap)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SplitTorus.rW_torus (χ : AddChar F Circle) (a b c d : F) (f : F × F → ℂ) {s : F} (hs : s ≠ 0) (x : F × F) :
    rW χ swapE (muS χ) 1 a b c d (fun y => f (y * (s, s⁻¹))) x =
      rW χ swapE (muS χ) 1 a b c d f (x * (s, s⁻¹)) := by sorry
