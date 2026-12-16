-- Prove2me | Theorems.hex_75.hex_31.Thm_GlobalTheory_RSnm_invT_invT
-- name    : GlobalTheory.RSnm.invT_invT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:02:20.332992+00:00
-- url     : https://prove2.me/theorems/753110a1-9695-5ba7-979b-0b01edd56b6f
-- title:
--   RSnm: inv T inv T
-- statement:
--   The RSnm construction uses the inv T inv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RsIntegralEntireTheta.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RsIntegralEntireTheta.lean#L21-L22

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeAdelicMatrixIntegralTranslate
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_d2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnMinAbsDetInvFundamentalDomainStatement
import Definitions.hex_c2.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinTypeIntegralEntireOfRapidDecayStatement
import Definitions.hex_2d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchwartzBruhatIntegrableMomentsStatement
import Definitions.hex_6f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsIntegralEntireTheta
import Theorems.hex_72.hex_c8.Thm_GlobalTheory_MeanDual_invT_invT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.ShortVecDecay
open GlobalTheory GlobalTheory.RSnm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.RSnm.invT_invT (g : GA E a) : invT a (Ad E) (invT a (Ad E) g) = g := by sorry
