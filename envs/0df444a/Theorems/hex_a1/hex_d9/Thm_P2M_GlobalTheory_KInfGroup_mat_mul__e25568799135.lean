-- Prove2me | Theorems.hex_a1.hex_d9.Thm_P2M_GlobalTheory_KInfGroup_mat_mul__e25568799135
-- name    : P2M_GlobalTheory_KInfGroup_mat_mul__e25568799135
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:37:47.542256+00:00
-- url     : https://prove2.me/theorems/a1d930d4-c452-588e-a4c6-f047e9a797df
-- title:
--   P2 M Global Theory KInf Group mat mul  e25568799135: P2 M Global Theory KInf Group mat mul  e25568799135
-- statement:
--   The P2 M Global Theory KInf Group mat mul  e25568799135 construction uses the P2 M Global Theory KInf Group mat mul  e25568799135 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanLevelSubgroupClosedMul.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanLevelSubgroupClosedMul.lean#L14-L14

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_1f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanLevelSubgroupClosedMul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KInfGroup
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {d : ℕ} {W : Spc F E d}

theorem P2M_GlobalTheory_KInfGroup_mat_mul__e25568799135 (g h : UA σ W.J) : mat (g * h) = mat g * mat h := by sorry

alias «GlobalTheory».«KInfGroup».«mat_mul'» := P2M_GlobalTheory_KInfGroup_mat_mul__e25568799135
