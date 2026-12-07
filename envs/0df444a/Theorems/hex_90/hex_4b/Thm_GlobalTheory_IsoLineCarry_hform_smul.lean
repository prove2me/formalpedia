-- Prove2me | Theorems.hex_90.hex_4b.Thm_GlobalTheory_IsoLineCarry_hform_smul
-- name    : GlobalTheory.IsoLineCarry.hform_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:49:54.462122+00:00
-- url     : https://prove2.me/theorems/904b7db7-9177-56f9-9254-be13f50f22da
-- title:
--   Iso Line Carry: hform smul
-- statement:
--   The Iso Line Carry construction uses the hform smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLineCosetRepresentatives.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLineCosetRepresentatives.lean#L17-L22

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_ae.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsSameLengthOneUnitaryOrbit
import Definitions.hex_d2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLineCosetRepresentatives
import Theorems.hex_b6.hex_cb.Thm_Formalism_L2_DIV_hform_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.IsoLineCarry
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.IsoLineCarry.hform_smul (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a b : E) (u : Fin n → E) :
    Formalism.UG.hform (σ : E →+* E) J (b • u) (a • u) = σ b * a * Formalism.UG.hform (σ : E →+* E) J u u := by sorry
