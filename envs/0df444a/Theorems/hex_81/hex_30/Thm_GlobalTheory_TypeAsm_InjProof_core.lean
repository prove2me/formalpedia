-- Prove2me | Theorems.hex_81.hex_30.Thm_GlobalTheory_TypeAsm_InjProof_core
-- name    : GlobalTheory.TypeAsm.InjProof.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:47:31.618294+00:00
-- url     : https://prove2.me/theorems/8130ad68-206e-5e47-8e44-67a588ea8dbe
-- title:
--   Inj Proof: core
-- statement:
--   The Inj Proof construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermDeterminedByFrameClassAndIsometry.lean#L51-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TermDeterminedByFrameClassAndIsometry.lean#L51-L149

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_62.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqCHolds
import Definitions.hex_c2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProofStatement
import Definitions.hex_90.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FibreCountOfPositions
import Definitions.hex_de.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermDeterminedByFrameClassAndIsometry
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.InjProof
open Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}

theorem GlobalTheory.TypeAsm.InjProof.core (F G₁ G₂ : FlagD H r) (γ n n' a : V ≃ₗ[K] V)
    (hG₁ : ∀ c, G₁.e c = γ (F.e c)) (hG₂ : ∀ c, G₂.e c = n (γ (a (n' (F.e c)))))
    (hn : ∀ x y, H.B (n x) (n y) = H.B x y)
    (hnX : ∀ x ∈ F.X, n x ∈ F.X) (hnP : ∀ x, (∀ b : Fin r, H.B (F.e b.castSucc) x = 0) → n x - x ∈ F.X)
    (hnsX : ∀ x ∈ F.X, n.symm x ∈ F.X)
    (hnsP : ∀ x, (∀ b : Fin r, H.B (F.e b.castSucc) x = 0) → n.symm x - x ∈ F.X)
    (hn'X : ∀ x ∈ F.X, n' x ∈ F.X) (hn'P : ∀ x, (∀ b : Fin r, H.B (F.e b.castSucc) x = 0) → n' x - x ∈ F.X)
    (hn'sX : ∀ x ∈ F.X, n'.symm x ∈ F.X)
    (ha : ∀ c, a (F.e c) = F.e c)
    (hI : ∀ x ∈ F.X, (∀ v ∈ V0 F G₁, H.B v x = 0) → x ∈ G₁.X)
    {v p y₁ y₂ : V} (hv : ∀ c, H.B (F.e c) v = 0) (hp : ∀ c, H.B (F.e c) p = 0)
    (hy₁ : y₁ ∈ wSp F G₁) (hy₁p : y₁ - p ∈ F.X) (hy₁v : y₁ - γ v ∈ G₁.X)
    (hy₂ : y₂ ∈ wSp F G₂) (hy₂p : y₂ - p ∈ F.X) (hy₂v : y₂ - n (γ (a (n' v))) ∈ G₂.X) :
    a v - v ∈ F.X := by sorry
