-- Prove2me | Theorems.hex_b4.hex_83.Thm_P2M_GlobalTheory_EisMidParam_stabL_inv__9124fd247dfc
-- name    : P2M_GlobalTheory_EisMidParam_stabL_inv__9124fd247dfc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:13:06.955901+00:00
-- url     : https://prove2.me/theorems/b483e60a-c6a7-5554-8c63-b765f4fb4fe3
-- title:
--   P2 M Global Theory Eis Mid Param stab L inv  9124fd247dfc: P2 M Global Theory Eis Mid Param stab L inv  9124fd247dfc
-- statement:
--   The P2 M Global Theory Eis Mid Param stab L inv  9124fd247dfc construction uses the P2 M Global Theory Eis Mid Param stab L inv  9124fd247dfc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinLineRepsExist.lean#L140-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinLineRepsExist.lean#L140-L150

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_da.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsExist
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
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.EisMidParam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem P2M_GlobalTheory_EisMidParam_stabL_inv__9124fd247dfc {x : Matrix (Fin n) (Fin 1) E} {g : GAd σ J} (hg : GlobalTheory.EisCT.StabL σ J x g) :
    GlobalTheory.EisCT.StabL σ J x g⁻¹ := by sorry

alias «GlobalTheory».«EisMidParam».«stabL_inv'» := P2M_GlobalTheory_EisMidParam_stabL_inv__9124fd247dfc
