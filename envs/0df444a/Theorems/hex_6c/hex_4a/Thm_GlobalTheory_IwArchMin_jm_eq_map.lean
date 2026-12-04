-- Prove2me | Theorems.hex_6c.hex_4a.Thm_GlobalTheory_IwArchMin_jm_eq_map
-- name    : GlobalTheory.IwArchMin.jm_eq_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:03:24.327235+00:00
-- url     : https://prove2.me/theorems/6c4a6805-fe72-5915-8352-4e7668457e10
-- title:
--   Iw Arch Min: jm eq map
-- statement:
--   The Iw Arch Min construction uses the jm eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchimedeanIwasawaDecomposition.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchimedeanIwasawaDecomposition.lean#L74-L77

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Definitions.hex_08.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanIwasawaDecomposition
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IwArchMin
open Matrix
variable {A : Type} [CommRing A] {n : ℕ}

theorem GlobalTheory.IwArchMin.jm_eq_map (e : A ≃+* ℂ) (ε : Fin n → Bool) :
    Formalism.REAL.Jm ε = (Matrix.diagonal fun i => if ε i then (1 : A) else -1).map (e : A →+* ℂ) := by sorry
