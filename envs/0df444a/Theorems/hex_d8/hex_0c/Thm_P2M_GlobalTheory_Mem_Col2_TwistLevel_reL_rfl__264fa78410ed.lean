-- Prove2me | Theorems.hex_d8.hex_0c.Thm_P2M_GlobalTheory_Mem_Col2_TwistLevel_reL_rfl__264fa78410ed
-- name    : P2M_GlobalTheory_Mem_Col2_TwistLevel_reL_rfl__264fa78410ed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:50:01.445488+00:00
-- url     : https://prove2.me/theorems/d80c2e5a-a201-59fe-a473-49ae1d80eb46
-- title:
--   P2 M Global Theory Mem Col2 Twist Level re L rfl  264fa78410ed: P2 M Global Theory Mem Col2 Twist Level re L rfl  264fa78410ed
-- statement:
--   The P2 M Global Theory Mem Col2 Twist Level re L rfl  264fa78410ed construction uses the P2 M Global Theory Mem Col2 Twist Level re L rfl  264fa78410ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReGLMemLevelVL.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReGLMemLevelVL.lean#L22-L28

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_63.hex_0a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitC
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_1d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReGLMemLevelVL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TwistLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_Mem_Col2_TwistLevel_reL_rfl__264fa78410ed {a : ℕ} (L : Submodule (𝓞 E) (Fin a → E)) : reL (rfl : a = a) L = L := by sorry

alias «GlobalTheory».«Mem».«Col2».«TwistLevel».«reL_rfl'» := P2M_GlobalTheory_Mem_Col2_TwistLevel_reL_rfl__264fa78410ed
