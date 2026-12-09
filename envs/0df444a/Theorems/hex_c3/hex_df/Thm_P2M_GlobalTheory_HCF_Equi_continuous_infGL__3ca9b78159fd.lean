-- Prove2me | Theorems.hex_c3.hex_df.Thm_P2M_GlobalTheory_HCF_Equi_continuous_infGL__3ca9b78159fd
-- name    : P2M_GlobalTheory_HCF_Equi_continuous_infGL__3ca9b78159fd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:24:36.775949+00:00
-- url     : https://prove2.me/theorems/c3df60b5-e3c8-5b16-9be2-03229538c0be
-- title:
--   P2 M Global Theory HCF Equi continuous inf GL  3ca9b78159fd: P2 M Global Theory HCF Equi continuous inf GL  3ca9b78159fd
-- statement:
--   The P2 M Global Theory HCF Equi continuous inf GL  3ca9b78159fd construction uses the P2 M Global Theory HCF Equi continuous inf GL  3ca9b78159fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFormsEquicontinuousOnBand.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraFormsEquicontinuousOnBand.lean#L15-L18

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_e8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraExistsReproducingTestFunctionGLStatement
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeSupWiderBandGenCentralEigenformsStatement
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_61.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFormsEquicontinuousOnBand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology Pointwise
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.Equi
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem P2M_GlobalTheory_HCF_Equi_continuous_infGL__3ca9b78159fd : Continuous (infGL E a) := by sorry

alias «GlobalTheory».«HCF».«Equi».«continuous_infGL'» := P2M_GlobalTheory_HCF_Equi_continuous_infGL__3ca9b78159fd
