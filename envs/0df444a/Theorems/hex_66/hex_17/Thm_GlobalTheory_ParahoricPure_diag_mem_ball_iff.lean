-- Prove2me | Theorems.hex_66.hex_17.Thm_GlobalTheory_ParahoricPure_diag_mem_ball_iff
-- name    : GlobalTheory.ParahoricPure.diag_mem_ball_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:42:38.320855+00:00
-- url     : https://prove2.me/theorems/66176132-41a5-5b8a-b963-20707355af81
-- title:
--   Parahoric Pure: diag mem ball iff
-- statement:
--   The Parahoric Pure construction uses the diag mem ball iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParahoricSchwartzMemSpanDatumTranslates.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParahoricSchwartzMemSpanDatumTranslates.lean#L65-L75

import Mathlib
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzVanishOffTranslates
import Definitions.hex_15.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCharDetFixHyperplaneEqZero
import Definitions.hex_3e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzMemSpanDatumTranslates
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
open GlobalTheory GlobalTheory.ParahoricPure
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] {r t : ℕ}

theorem GlobalTheory.ParahoricPure.diag_mem_ball_iff {ϖ : O} (hϖ : Irreducible ϖ) (L : Matrix (Fin r) (Fin r) O)
    (w : Matrix (Fin r ⊕ Fin t) (Fin r) O) :
    (∃ z : Matrix (Fin r ⊕ Fin t) (Fin r) O,
      (Matrix.fromBlocks L 0 0 (1 : Matrix (Fin t) (Fin t) O)).map (algebraMap O K) * w.map (algebraMap O K) =
      (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) O) (0 : Matrix (Fin t) (Fin r) O) + ϖ • z).map (algebraMap O K)) ↔
    (L.map (IsLocalRing.residue O) * (w.map (IsLocalRing.residue O)).toRows₁ = 1 ∧
      (w.map (IsLocalRing.residue O)).toRows₂ = 0) := by sorry
