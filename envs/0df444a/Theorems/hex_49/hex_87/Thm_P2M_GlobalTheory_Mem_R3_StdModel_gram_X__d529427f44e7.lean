-- Prove2me | Theorems.hex_49.hex_87.Thm_P2M_GlobalTheory_Mem_R3_StdModel_gram_X__d529427f44e7
-- name    : P2M_GlobalTheory_Mem_R3_StdModel_gram_X__d529427f44e7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:23.798552+00:00
-- url     : https://prove2.me/theorems/49874719-b903-5301-b6c1-a3429f8db43e
-- title:
--   P2 M Global Theory Mem R3 Std Model gram X  d529427f44e7: P2 M Global Theory Mem R3 Std Model gram X  d529427f44e7
-- statement:
--   The P2 M Global Theory Mem R3 Std Model gram X  d529427f44e7 construction uses the P2 M Global Theory Mem R3 Std Model gram X  d529427f44e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsWtOfParUnique.lean#L279-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsWtOfParUnique.lean#L279-L284

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefDualPair
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_e7.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsWtOfParUnique
import Theorems.hex_6c.hex_b7.Thm_GlobalTheory_Mass_UnimodLoc_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Col Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open GlobalTheory.Mem GlobalTheory.Mem.Col2
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.StdModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_GlobalTheory_Mem_R3_StdModel_gram_X__d529427f44e7 (X : Stages) {px : PreX X.B.toPre} (I : ColIn X.B px) (hI : I.Ok) : X.toD7.sp.X'.gram = 1 := by sorry

alias «GlobalTheory».«Mem».«R3».«StdModel».«gram_X'» := P2M_GlobalTheory_Mem_R3_StdModel_gram_X__d529427f44e7
