-- Prove2me | Theorems.hex_b4.hex_28.Thm_GlobalTheory_FlagChi_matIn_int
-- name    : GlobalTheory.FlagChi.matIn_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:56:50.420856+00:00
-- url     : https://prove2.me/theorems/b4280110-39ce-4592-8ee7-aae08049b769
-- title:
--   Flag Chi: mat In int
-- statement:
--   The Flag Chi construction uses the mat In int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CharacterArgumentCongrRootEntrySumMod.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CharacterArgumentCongrRootEntrySumMod.lean#L70-L80

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_5a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterArgumentCongrRootEntrySumMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagChi
open Formalism.L2.SG.Pf.unitaryCongruence

theorem GlobalTheory.FlagChi.matIn_int (I : AutInst) {β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)} {x : I.Gf}
    (hx : (x : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) ∈ St β) (i j : Fin I.n) :
    matIn I β x i j ∈ IntAf I.F I.E := by sorry
