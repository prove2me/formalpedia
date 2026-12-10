-- Prove2me | Theorems.hex_d5.hex_51.Thm_GlobalTheory_BigOn_splitPartRealisationWithScalars_char_of_weak
-- name    : GlobalTheory.BigOn.splitPartRealisationWithScalars_char_of_weak
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:28:45.09878+00:00
-- url     : https://prove2.me/theorems/d551bf19-f607-55db-b5a3-594243247961
-- title:
--   Big On: split Part Realisation With Scalars char of weak
-- statement:
--   The Big On construction uses the split Part Realisation With Scalars char of weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPartRealisationWithScalarsCharOfWeak.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPartRealisationWithScalarsCharOfWeak.lean#L13-L17

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_1a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReScalNonzeroIndexPlaceIff
import Definitions.hex_9c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPartNonzeroIndexPlacesTwistedStatement
import Definitions.hex_55.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPartRealisationWithScalarsCharOfWeak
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BigOn

theorem GlobalTheory.BigOn.splitPartRealisationWithScalars_char_of_weak : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : Formalism.MainNotions.G.Inst D L) (Gl : Formalism.MainNotions.G.LatInst D) (Kc : Formalism.MainNotions.G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl Kc Y cX) (Csz : ℝ) (p : PtAt ex Csz), p.R.toRealDat.ExAt → SingleIndexPlacesAreTwisted p → (R2 p).Char (F2 p) := by sorry
