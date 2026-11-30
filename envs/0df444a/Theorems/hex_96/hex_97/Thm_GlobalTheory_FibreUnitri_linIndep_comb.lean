-- Prove2me | Theorems.hex_96.hex_97.Thm_GlobalTheory_FibreUnitri_linIndep_comb
-- name    : GlobalTheory.FibreUnitri.linIndep_comb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:56:25.059797+00:00
-- url     : https://prove2.me/theorems/9697dfef-463c-5d5c-acaa-18e2a5a7647f
-- title:
--   Fibre Unitri: lin Indep comb
-- statement:
--   The Fibre Unitri construction uses the lin Indep comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramMapFibreMeasureUnitriangularInvariant.lean#L77-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramMapFibreMeasureUnitriangularInvariant.lean#L77-L91

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFacts
import Definitions.hex_d2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreFamilyUnique
import Definitions.hex_74.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularColumnOpsPreserveHaarTuplesHermitiaStatement
import Definitions.hex_fe.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapFibreMeasureUnitriangularInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.FibreUnitri
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E)

theorem GlobalTheory.FibreUnitri.linIndep_comb {M a : ℕ} (m m' : Matrix (Fin a) (Fin a) (R ⊗[F] E)) (h : m' * m = 1)
    (X : Fin a → Fin M → R ⊗[F] E) (hX : LinearIndependent (R ⊗[F] E) X) :
    LinearIndependent (R ⊗[F] E) (fun b => ∑ c, m c b • X c) := by sorry
