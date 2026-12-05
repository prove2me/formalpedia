-- Prove2me | Theorems.hex_74.hex_5a.Thm_UpperTheory_V_WeylC_eOf_piK
-- name    : UpperTheory.V.WeylC.eOf_piK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:51:46.257813+00:00
-- url     : https://prove2.me/theorems/745a9f08-e67d-56c2-bc39-15950fe42540
-- title:
--   Weyl C: e Of pi K
-- statement:
--   The Weyl C construction uses the e Of pi K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L63-L65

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

theorem UpperTheory.V.WeylC.eOf_piK {M : T → GL (Fin a) (Cinf E) → Matrix κ κ ℂ} (h : ∀ t, IsReg (M t)) (h1 : ∀ t, M t 1 = 1)
    (τ : E →+* ℂ) (i j : Fin a) : eOf (fun y => piK fun t => M t y) τ i j = ∑ t, intersection_update_fsHerm_neg_one t (eOf (M t) τ i j) := by sorry
