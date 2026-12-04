-- Prove2me | Theorems.hex_91.hex_cd.Thm_Formalism_IndefR_Fock_Der_qGen_dGen
-- name    : Formalism.IndefR.Fock.Der.qGen_dGen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:30:34.740486+00:00
-- url     : https://prove2.me/theorems/91cd4de4-0002-5729-9067-0db063afd4fc
-- title:
--   Der: q Gen d Gen
-- statement:
--   The Der construction uses the q Gen d Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L952-L976
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L952-L976

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {σ K : Type} [DecidableEq σ] [Fintype K] [DecidableEq K]

theorem Formalism.IndefR.Fock.Der.qGen_dGen (ι : K → σ) (hι : Function.Injective ι) (M N : K → K → ℂ) (c d c' d' : K → ℂ)
    (hc : ∀ k, c' k = ∑ j, (M k j * c j + (N k j + N j k) / 2 * d j))
    (hd : ∀ k, d' k = ∑ j, ((starRingEnd ℂ (N k j) + starRingEnd ℂ (N j k)) / 2 * c j - M j k * d j))
    (P : MvPolynomial σ ℂ) :
    qGen ι M N (dGen ι c d P) - dGen ι c d (qGen ι M N P) = dGen ι c' d' P := by sorry
