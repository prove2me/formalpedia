-- Prove2me | Theorems.hex_56.hex_83.Thm_UpperTheory_V_WeylC_isReg_conj
-- name    : UpperTheory.V.WeylC.isReg_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:51:54.77692+00:00
-- url     : https://prove2.me/theorems/568345b2-54f0-5bd4-8436-9c074d634e2e
-- title:
--   Weyl C: is Reg conj
-- statement:
--   The Weyl C construction uses the is Reg conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L20-L27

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
omit [NumberField E]

theorem UpperTheory.V.WeylC.isReg_conj {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] {M : GL (Fin a) (Cinf E) → Matrix ι κ ℂ} (h : IsReg M)
    (B : Matrix ι' ι ℂ) (A : Matrix κ κ' ℂ) : IsReg fun y => B * M y * A := by sorry
