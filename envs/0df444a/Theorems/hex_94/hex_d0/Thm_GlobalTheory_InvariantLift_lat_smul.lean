-- Prove2me | Theorems.hex_94.hex_d0.Thm_GlobalTheory_InvariantLift_lat_smul
-- name    : GlobalTheory.InvariantLift.lat_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:00:00.22607+00:00
-- url     : https://prove2.me/theorems/94d03bc0-dbe3-5e94-b385-35dd1cffc392
-- title:
--   Invariant Lift: lat smul
-- statement:
--   The Invariant Lift construction uses the lat smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiQuotientInvariantsLiftRationally.lean#L420-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiQuotientInvariantsLiftRationally.lean#L420-L428

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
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
open GlobalTheory GlobalTheory.InvariantLift
open TensorProduct Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.N
variable {R F LL O G : Type} [CommRing R] [Field F] [Field LL] [CommRing O] [Algebra R F]
  [Algebra F LL] [Algebra O LL] [Algebra R O] [TopologicalSpace LL] [Group G] [TopologicalSpace G]

theorem GlobalTheory.InvariantLift.lat_smul
    (hc : ∀ c, algebraMap O LL (algebraMap R O c) = algebraMap F LL (algebraMap R F c))
    (T : LocLat G F LL O) :
    letI : Module R ↥T.L.T := Module.compHom ↥T.L.T (algebraMap R O)
    ∀ (c : R) (t : ↥T.L.T), T.L.T.subtype.toAddMonoidHom (c • t) =
      algebraMap R F c • T.L.T.subtype.toAddMonoidHom t := by sorry
