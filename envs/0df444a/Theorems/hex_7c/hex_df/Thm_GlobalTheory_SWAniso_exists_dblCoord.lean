-- Prove2me | Theorems.hex_7c.hex_df.Thm_GlobalTheory_SWAniso_exists_dblCoord
-- name    : GlobalTheory.SWAniso.exists_dblCoord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:59.066352+00:00
-- url     : https://prove2.me/theorems/7cdfdf93-0f64-5dc1-addc-1c4cca9515ba
-- title:
--   SWAniso: exists dbl Coord
-- statement:
--   The SWAniso construction uses the exists dbl Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsRationalDblCoord.lean#L32-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsRationalDblCoord.lean#L32-L87

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetGramOfHermitianSelfDualLatticeSpace
import Definitions.hex_a0.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsRationalDblCoord_fc0d7e7d8715338f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory GlobalTheory.SWAniso
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Invertible (2 : R)] {n m : ℕ}

theorem GlobalTheory.SWAniso.exists_dblCoord (c : A →ₐ[R] A) (ξ : A) (J : Matrix (Fin n) (Fin n) A) (J' : Matrix (Fin m) (Fin m) A)
    (d : Darboux (symp c ξ J J') (Fin n × Fin m)) :
    ∃ co : Darboux (symp c ξ (dblGram finSumFinEquiv J) J') (Fin (n + n) × Fin m), ∀ u i j,
      let a := d.e fun i => u (finSumFinEquiv (.inl i))
      let b := d.e fun i => u (finSumFinEquiv (.inr i))
      (co.e u).1 (finSumFinEquiv (.inl i), j) = a.1 (i, j) - b.1 (i, j) ∧
      (co.e u).1 (finSumFinEquiv (.inr i), j) = a.2 (i, j) - b.2 (i, j) ∧
      (co.e u).2 (finSumFinEquiv (.inl i), j) = ⅟(2 : R) * (a.2 (i, j) + b.2 (i, j)) ∧
      (co.e u).2 (finSumFinEquiv (.inr i), j) = -(⅟(2 : R) * (a.1 (i, j) + b.1 (i, j))) := by sorry
