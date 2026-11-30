-- Prove2me | Theorems.hex_8c.hex_ef.Thm_GlobalTheory_WeilTieCompare_hHom_kap
-- name    : GlobalTheory.WeilTieCompare.hHom_kap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:39:21.94525+00:00
-- url     : https://prove2.me/theorems/8cefc73c-8006-5eb0-ab93-aee967f7b63e
-- title:
--   Weil Tie Compare: h Hom kap
-- statement:
--   The Weil Tie Compare construction uses the h Hom kap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsSplitIdemIff.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsSplitIdemIff.lean#L58-L66

import Mathlib
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OmegaUpDownForms
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_b1.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsDetRoot
import Definitions.hex_05.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsSplitIdemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.WeilTieCompare.hHom_kap {A B : HSp D} (hr : A.rank ≤ B.rank) (x y : WA A B) :
    hHom A B (kap A B y) (kap A B x) = HeisenbergWeilMatrices.herm x y := by sorry
