-- Prove2me | Theorems.hex_ac.hex_9c.Thm_GlobalTheory_ScalW_prjM_mulVec
-- name    : GlobalTheory.ScalW.prjM_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:46:09.007371+00:00
-- url     : https://prove2.me/theorems/ac9cbe55-c15e-57f5-b263-29e7ebb1020c
-- title:
--   Scal W: prj M mul Vec
-- statement:
--   The Scal W construction uses the prj M mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ScalWIdent.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ScalWIdent.lean#L41-L42

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_02.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ScalWIdent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ScalW
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem GlobalTheory.ScalW.prjM_mulVec (y : VA X.B.I) : prjM X u *ᵥ y = prj X u y := by sorry
