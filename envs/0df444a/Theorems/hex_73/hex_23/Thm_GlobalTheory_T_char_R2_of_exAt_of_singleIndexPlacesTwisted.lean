-- Prove2me | Theorems.hex_73.hex_23.Thm_GlobalTheory_T_char_R2_of_exAt_of_singleIndexPlacesTwisted
-- name    : GlobalTheory.T.char_R2_of_exAt_of_singleIndexPlacesTwisted
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:14:04.927433+00:00
-- url     : https://prove2.me/theorems/7323cd3a-4bc0-561f-9754-33a3e0f9b0bf
-- title:
--   T: char R2 of ex At of single Index Places Twisted
-- statement:
--   The T construction uses the char R2 of ex At of single Index Places Twisted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPartRealisationWithScalarsCharOfWeakStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPartRealisationWithScalarsCharOfWeakStatement.lean#L8-L9

import Mathlib
import Definitions.hex_55.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPartRealisationWithScalarsCharOfWeak
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_cd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPartRealisationWithScalarsCharOfWeakStatement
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
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.char_R2_of_exAt_of_singleIndexPlacesTwisted : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : Formalism.MainNotions.G.Inst D L) (Gl : Formalism.MainNotions.G.LatInst D) (Kc : Formalism.MainNotions.G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl Kc Y cX) (Csz : ℝ) (p : PtAt ex Csz), p.R.toRealDat.ExAt → SingleIndexPlacesAreTwisted p → (R2 p).Char (F2 p) := by sorry
