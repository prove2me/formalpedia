-- Prove2me | Theorems.hex_76.hex_50.Thm_GlobalTheory_Cyc_exists_form_lat
-- name    : GlobalTheory.Cyc.exists_form_lat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:34:19.150993+00:00
-- url     : https://prove2.me/theorems/76505cc9-02e5-4194-9fe2-d0b894743734
-- title:
--   Cyc: exists form lat
-- statement:
--   The Cyc construction uses the exists form lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsContinuousGaloisLatticeMatrixIntegral.lean#L107-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsContinuousGaloisLatticeMatrixIntegral.lean#L107-L125

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cyc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]
variable {G R F L O : Type} [Group G] [TopologicalSpace G] [CommRing R] [Field F] [Field L]
  [Algebra F L] [CommRing O] [Algebra O L] [TopologicalSpace L] [Algebra R O]

theorem GlobalTheory.Cyc.exists_form_lat [IsDomain R] [Algebra R F] [IsFractionRing R F]
    (hc : ∀ c : R, algebraMap O L (algebraMap R O c) = algebraMap F L (algebraMap R F c))
    (T : LocLat G F L O) {ι : Type} :
    letI := Module.compHom ↥T.L.T (algebraMap R O)
    ∀ (b : Module.Basis ι R ↥T.L.T) (i : ι),
      ∃ φ : T.V →ₗ[F] F, ∀ x : ↥T.L.T, φ x.1 = algebraMap R F (b.repr x i) := by sorry
