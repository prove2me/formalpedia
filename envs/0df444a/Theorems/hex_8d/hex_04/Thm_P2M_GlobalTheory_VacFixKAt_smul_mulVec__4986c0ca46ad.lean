-- Prove2me | Theorems.hex_8d.hex_04.Thm_P2M_GlobalTheory_VacFixKAt_smul_mulVec__4986c0ca46ad
-- name    : P2M_GlobalTheory_VacFixKAt_smul_mulVec__4986c0ca46ad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:16:11.756482+00:00
-- url     : https://prove2.me/theorems/8d04d179-0f85-5ace-8cb9-077ad4f12251
-- title:
--   P2 M Global Theory Vac Fix KAt smul mul Vec  4986c0ca46ad: P2 M Global Theory Vac Fix KAt smul mul Vec  4986c0ca46ad
-- statement:
--   The P2 M Global Theory Vac Fix KAt smul mul Vec  4986c0ca46ad construction uses the P2 M Global Theory Vac Fix KAt smul mul Vec  4986c0ca46ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactFixesVacuumNonsplit.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactFixesVacuumNonsplit.lean#L63-L66

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLatticeStabiliserFixesVacuumStatement
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_20.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFixesVacuumNonsplit
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.VacFixKAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_VacFixKAt_smul_mulVec__4986c0ca46ad {d : ℕ} (u : AF F) (M : Matrix (Fin d) (Fin d) (AE F E)) (z : Fin d → AE F E) :
    (u • M) *ᵥ z = u • (M *ᵥ z) := by sorry

alias «GlobalTheory».«VacFixKAt».«smul_mulVec'» := P2M_GlobalTheory_VacFixKAt_smul_mulVec__4986c0ca46ad
