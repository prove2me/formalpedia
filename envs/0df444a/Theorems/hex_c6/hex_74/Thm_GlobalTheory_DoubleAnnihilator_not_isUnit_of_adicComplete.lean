-- Prove2me | Theorems.hex_c6.hex_74.Thm_GlobalTheory_DoubleAnnihilator_not_isUnit_of_adicComplete
-- name    : GlobalTheory.DoubleAnnihilator.not_isUnit_of_adicComplete
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:28:44.731805+00:00
-- url     : https://prove2.me/theorems/c6743722-19ae-5849-bd28-5657fb789b39
-- title:
--   Double Annihilator: not is Unit of adic Complete
-- statement:
--   The Double Annihilator construction uses the not is Unit of adic Complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemOfForallAnnihilatorAnnihilatorFieldModInteger.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemOfForallAnnihilatorAnnihilatorFieldModInteger.lean#L92-L99

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_c1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfForallAnnihilatorAnnihilatorFieldModInteger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.DoubleAnnihilator
variable {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
local notation "QE" => LL ⧸ LinearMap.range (Algebra.linearMap O LL)

theorem GlobalTheory.DoubleAnnihilator.not_isUnit_of_adicComplete [Nontrivial O] (ℓ : O) (h : IsAdicComplete (Ideal.span {ℓ}) O) :
    ¬ IsUnit ℓ := by sorry
