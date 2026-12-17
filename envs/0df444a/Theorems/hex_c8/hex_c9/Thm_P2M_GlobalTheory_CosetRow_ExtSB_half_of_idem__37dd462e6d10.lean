-- Prove2me | Theorems.hex_c8.hex_c9.Thm_P2M_GlobalTheory_CosetRow_ExtSB_half_of_idem__37dd462e6d10
-- name    : P2M_GlobalTheory_CosetRow_ExtSB_half_of_idem__37dd462e6d10
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:04:49.844961+00:00
-- url     : https://prove2.me/theorems/c8c9d1cd-65f9-529a-8946-fd62460d9b88
-- title:
--   P2 M Global Theory Coset Row Ext SB half of idem  37dd462e6d10: P2 M Global Theory Coset Row Ext SB half of idem  37dd462e6d10
-- statement:
--   The P2 M Global Theory Coset Row Ext SB half of idem  37dd462e6d10 construction uses the P2 M Global Theory Coset Row Ext SB half of idem  37dd462e6d10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSBHalfHalfExtensionLatticeIndicatorFn.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSBHalfHalfExtensionLatticeIndicatorFn.lean#L12-L14

import Mathlib
import Definitions.hex_da.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMemLatOIdem
import Definitions.hex_ae.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSBHalfHalfExtensionLatticeIndicatorFn
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.CosetRow GlobalTheory.CosetRow.ExtSB
variable {D : D7} {m n : ℕ}

theorem P2M_GlobalTheory_CosetRow_ExtSB_half_of_idem__37dd462e6d10 {b : AE D} (hb : b * b = b) (t : Mx D m n) : IsHalf b (b • t) := by sorry

alias «GlobalTheory».«CosetRow».«ExtSB».«half_of_idem'» := P2M_GlobalTheory_CosetRow_ExtSB_half_of_idem__37dd462e6d10
