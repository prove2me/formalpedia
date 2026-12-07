-- Prove2me | Theorems.hex_b8.hex_e1.Thm_GlobalTheory_HermLocDualBasis_form_rows
-- name    : GlobalTheory.HermLocDualBasis.form_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:25:56.727217+00:00
-- url     : https://prove2.me/theorems/b8e1161d-94de-5547-83de-cd253a2acc96
-- title:
--   Herm Loc Dual Basis: form rows
-- statement:
--   The Herm Loc Dual Basis construction uses the form rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisWithDualBasisInHermitianLatticeAwayPl.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisWithDualBasisInHermitianLatticeAwayPl.lean#L51-L56

import Mathlib
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_c8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPrincipalIdealRingLoc
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_c5.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAdeleSupportedAtFinitePlaceOfSupportedAt
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralPointsIndicatorIsVacuum
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrAt
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_53.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisWithDualBasisInHermitianLatticeAwayPl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.HermLocDualBasis
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F)
omit [NumberField F]

theorem GlobalTheory.HermLocDualBasis.form_rows (σ : E →ₐ[F] E) {n : ℕ} (J P Q : Matrix (Fin n) (Fin n) E) (k l : Fin n) :
    form σ J (P k) (Q l) = (P * J * (Q.map σ)ᵀ) k l := by sorry
