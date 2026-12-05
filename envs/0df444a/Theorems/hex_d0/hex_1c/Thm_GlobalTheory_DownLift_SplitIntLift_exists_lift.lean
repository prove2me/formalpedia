-- Prove2me | Theorems.hex_d0.hex_1c.Thm_GlobalTheory_DownLift_SplitIntLift_exists_lift
-- name    : GlobalTheory.DownLift.SplitIntLift.exists_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T21:01:34.858699+00:00
-- url     : https://prove2.me/theorems/d01c9f93-da83-595a-a626-7f90422e0bd9
-- title:
--   Split Int Lift: exists lift
-- statement:
--   The Split Int Lift construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPlaceUnitaryIntegralMatrixKeepsLattice.lean#L21-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPlaceUnitaryIntegralMatrixKeepsLattice.lean#L21-L49

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartProperties
import Definitions.hex_d8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondence
import Definitions.hex_d9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceUnitaryIntegralMatrixKeepsLattice
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_15.hex_45.Thm_GlobalTheory_Member_Arch_exists_lift
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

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
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitIntLift

theorem GlobalTheory.DownLift.SplitIntLift.exists_lift {R K O : Type} [CommRing R] [CommRing K] [CommRing O] {n : ℕ} (S : Subring R) (π : R →+* K)
    (ι : O →+* K) (p : S) (hinj : ∀ x, π x = 0 → (p : R) * x = 0) (hl : ∀ o, ∃ s : S, π s = ι o)
    (h : GL (Fin n) O) (β g : GL (Fin n) R)
    (hg : (Matrix.GeneralLinearGroup.map π β)⁻¹ * Matrix.GeneralLinearGroup.map π g * Matrix.GeneralLinearGroup.map π β =
      Matrix.GeneralLinearGroup.map ι h) :
    ∃ (Y : Matrix (Fin n) (Fin n) S) (u : S), (∀ i j, π (Y i j) = ι (h.1 i j)) ∧ u * Y.det = p ∧
      (p : R) • g.1 = (p : R) • (β.1 * Y.map S.subtype * (β⁻¹).1) := by sorry
