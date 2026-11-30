-- Prove2me | Theorems.hex_99.hex_3b.Thm_GlobalTheory_EtC_GmPhiNat_pull_spMap_comp
-- name    : GlobalTheory.EtC.GmPhiNat.pull_spMap_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:36.871856+00:00
-- url     : https://prove2.me/theorems/993b1f97-2c3e-5dba-a900-259a5368d04f
-- title:
--   Gm Phi Nat: pull sp Map comp
-- statement:
--   The Gm Phi Nat construction uses the pull sp Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullSpMapComp.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullSpMapComp.lean#L34-L36

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.GmPhiNat

theorem GlobalTheory.EtC.GmPhiNat.pull_spMap_comp (q : ℕ) {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B) (g : B →+* D) (n i : ℤ)
    (x : Ht q (sp A) n i) : pull _ (spMap (g.comp f)) _ n x = pull _ (spMap g) _ n (pull _ (spMap f) _ n x) := by sorry
