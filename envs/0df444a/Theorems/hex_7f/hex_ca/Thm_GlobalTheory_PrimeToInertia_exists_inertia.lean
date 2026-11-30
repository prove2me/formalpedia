-- Prove2me | Theorems.hex_7f.hex_ca.Thm_GlobalTheory_PrimeToInertia_exists_inertia
-- name    : GlobalTheory.PrimeToInertia.exists_inertia
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:23:38.360634+00:00
-- url     : https://prove2.me/theorems/7fcabba2-f105-5591-aba3-0c6413a4a4ee
-- title:
--   Prime To Inertia: exists inertia
-- statement:
--   The Prime To Inertia construction uses the exists inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L390-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L390-L435

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_4f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCohomologyVanishesOfPrimeToLNormalNoInStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.PrimeToInertia
open GlobalTheory.TameInertiaGen
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}

theorem GlobalTheory.PrimeToInertia.exists_inertia (bkP : BKPh X) (i : X.Tw) (s : X.Sig i) (h : GalHyp bkP i s)
    (v : HeightOneSpectrum (𝓞 D.host.E)) (hv : v ∈ Spl (X := X) i) :
    ∃ σ ∈ Ine (F := D.host.E) (N.plOm.1 v), IsUnit (Tmat i s σ - 1).det := by sorry
