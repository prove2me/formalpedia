-- Prove2me | Theorems.hex_9c.hex_4f.Thm_GlobalTheory_LowerMembers_kset_apply_eq_zero
-- name    : GlobalTheory.LowerMembers.kset_apply_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:23:56.894646+00:00
-- url     : https://prove2.me/theorems/9c4ff0ce-be27-5ab5-bbe1-fccc70698501
-- title:
--   Lower Members: kset apply eq zero
-- statement:
--   The Lower Members construction uses the kset apply eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SignBlockDeterminantMulMaximalCompact.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SignBlockDeterminantMulMaximalCompact.lean#L13-L18

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_71.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignBlockDeterminantMulMaximalCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LowerMembers

theorem GlobalTheory.LowerMembers.kset_apply_eq_zero {n : ℕ} {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Formalism.REAL.Kset ε)
    {i j : Fin n} (hij : ε i ≠ ε j) : g i j = 0 := by sorry
