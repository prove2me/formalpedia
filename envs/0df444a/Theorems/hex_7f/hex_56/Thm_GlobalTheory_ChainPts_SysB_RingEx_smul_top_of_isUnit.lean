-- Prove2me | Theorems.hex_7f.hex_56.Thm_GlobalTheory_ChainPts_SysB_RingEx_smul_top_of_isUnit
-- name    : GlobalTheory.ChainPts.SysB.RingEx.smul_top_of_isUnit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:45:35.489416+00:00
-- url     : https://prove2.me/theorems/7f56e096-7242-5336-9194-b370ea9f69de
-- title:
--   Ring Ex: smul top of is Unit
-- statement:
--   The Ring Ex construction uses the smul top of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyRChainOfIsUnit.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyRChainOfIsUnit.lean#L83-L87

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_77.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeFiniteProjectiveReflexive
import Definitions.hex_90.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycPerfd
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDualAndRangeDualMapBaseChange
import Definitions.hex_f2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyRChainOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct
open scoped Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingEx
open GlobalTheory.PDivGroup GlobalTheory.RingChain GlobalTheory.PerfdLat GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published

theorem GlobalTheory.ChainPts.SysB.RingEx.smul_top_of_isUnit {A X : Type} [CommRing A] [AddCommGroup X] [Module A X] {a : A} (ha : IsUnit a) :
    a • (⊤ : Submodule A X) = ⊤ := by sorry
