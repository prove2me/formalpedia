-- Prove2me | Theorems.hex_c6.hex_83.Thm_GlobalTheory_SWAniso_symp_dblGram
-- name    : GlobalTheory.SWAniso.symp_dblGram
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:15:15.03778+00:00
-- url     : https://prove2.me/theorems/c68393c2-20fd-5a87-a6f2-7c3743448329
-- title:
--   SWAniso: symp dbl Gram
-- statement:
--   The SWAniso construction uses the symp dbl Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsRationalDblCoord.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsRationalDblCoord.lean#L21-L30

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
omit [Invertible (2 : R)]

theorem GlobalTheory.SWAniso.symp_dblGram (c : A →ₐ[R] A) (ξ : A) (J : Matrix (Fin n) (Fin n) A) (J' : Matrix (Fin m) (Fin m) A)
    (u v : Matrix (Fin (n + n)) (Fin m) A) :
    symp c ξ (dblGram finSumFinEquiv J) J' u v =
      symp c ξ J J' (fun i => u (finSumFinEquiv (.inl i))) (fun i => v (finSumFinEquiv (.inl i))) -
        symp c ξ J J' (fun i => u (finSumFinEquiv (.inr i))) (fun i => v (finSumFinEquiv (.inr i))) := by sorry
