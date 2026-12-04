-- Prove2me | Theorems.hex_84.hex_8f.Thm_UpperTheory_V_WeylC_isReg_piK
-- name    : UpperTheory.V.WeylC.isReg_piK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:51:55.871642+00:00
-- url     : https://prove2.me/theorems/848f4787-8f1a-570e-bfc5-c0f14079db77
-- title:
--   Weyl C: is Reg pi K
-- statement:
--   The Weyl C construction uses the is Reg pi K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L47-L52

import Mathlib
import Definitions.hex_b9.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_AlgInfCharIff
import Definitions.hex_36.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_IsRegConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh Topology
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable {T κ : Type} [Fintype T] [DecidableEq T] [Fintype κ] [DecidableEq κ]
omit [NumberField E]

theorem UpperTheory.V.WeylC.isReg_piK {M : T → GL (Fin a) (Cinf E) → Matrix κ κ ℂ} (h : ∀ t, IsReg (M t)) :
    IsReg fun y => piK fun t => M t y := by sorry
