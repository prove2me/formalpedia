-- Prove2me | Theorems.hex_cf.hex_4b.Thm_UpperTheory_V_WeylC_dOf_conj
-- name    : UpperTheory.V.WeylC.dOf_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:03:39.915482+00:00
-- url     : https://prove2.me/theorems/cf4b5e78-1d30-5033-8779-3e7c5ca7e86b
-- title:
--   Weyl C: d Of conj
-- statement:
--   The Weyl C construction uses the d Of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L29-L37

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

theorem UpperTheory.V.WeylC.dOf_conj {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] {M : GL (Fin a) (Cinf E) → Matrix ι κ ℂ} (h : IsReg M)
    (B : Matrix ι' ι ℂ) (A : Matrix κ κ' ℂ) (X : Lie E a) : dOf (fun y => B * M y * A) X = B * dOf M X * A := by sorry
