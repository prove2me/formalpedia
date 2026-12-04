-- Prove2me | Theorems.hex_59.hex_8d.Thm_GlobalTheory_IsotropicPartner_hf_symm
-- name    : GlobalTheory.IsotropicPartner.hf_symm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:55:55.951909+00:00
-- url     : https://prove2.me/theorems/598d26f0-10ce-58ef-b538-3b2fcc9060dc
-- title:
--   Isotropic Partner: hf symm
-- statement:
--   The Isotropic Partner construction uses the hf symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairChangeOfBasis.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairChangeOfBasis.lean#L20-L23

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_66.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairChangeOfBasis
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
open GlobalTheory GlobalTheory.IsotropicPartner
open scoped ComplexOrder

theorem GlobalTheory.IsotropicPartner.hf_symm {n : ℕ} (d : Fin n → ℂ) (hd : ∀ i, star (d i) = d i) (x y : Fin n → ℂ) :
    hf d y x = star (hf d x y) := by sorry
