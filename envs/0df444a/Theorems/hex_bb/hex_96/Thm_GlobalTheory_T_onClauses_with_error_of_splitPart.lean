-- Prove2me | Theorems.hex_bb.hex_96.Thm_GlobalTheory_T_onClauses_with_error_of_splitPart
-- name    : GlobalTheory.T.onClauses_with_error_of_splitPart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T08:27:22.741811+00:00
-- url     : https://prove2.me/theorems/bb968ebf-263c-53ff-9fa8-52a3eff23d7c
-- title:
--   T: on Clauses with error of split Part
-- statement:
--   The T construction uses the on Clauses with error of split Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnClausesWithErrorOfSplitPartStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnClausesWithErrorOfSplitPartStatement.lean#L8-L9

import Mathlib
import Definitions.hex_90.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnClausesWithErrorOfSplitPart
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_21.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnClausesWithErrorOfSplitPartStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.onClauses_with_error_of_splitPart : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : Formalism.MainNotions.G.Inst D L) (Gl : Formalism.MainNotions.G.LatInst D) (Kc : Formalism.MainNotions.G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl Kc Y cX) (Csz : ℝ) (p : PtAt ex Csz), ∀ (C CH : ℝ) (err : HeightOneSpectrum (𝓞 D.what₂.LL) → Fin D.R.m → ℝ), ONwith (S2 p) ((R2 p).num (F2 p) C CH) err → ONwith (p.S false) (p.N C CH) err ∧ (p.S false).D = (S2 p).D := by sorry
