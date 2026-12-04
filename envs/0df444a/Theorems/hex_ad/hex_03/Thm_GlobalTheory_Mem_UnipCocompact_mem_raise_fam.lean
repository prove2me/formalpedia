-- Prove2me | Theorems.hex_ad.hex_03.Thm_GlobalTheory_Mem_UnipCocompact_mem_raise_fam
-- name    : GlobalTheory.Mem.UnipCocompact.mem_raise_fam
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:49:37.109506+00:00
-- url     : https://prove2.me/theorems/ad03e41f-36e3-5d04-8eef-40cc69173202
-- title:
--   Unip Cocompact: mem raise fam
-- statement:
--   The Unip Cocompact construction uses the mem raise fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsotropicUnipotentRadicalsRationalCocompact.lean#L276-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsotropicUnipotentRadicalsRationalCocompact.lean#L276-L323

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.UnipCocompact
variable {S : Type} [Ring S] {st : S →+ S}
variable {ι : Type} [Fintype ι] (ε : ι → S) (w : ι → ℤ)
variable {ε w}
variable {κ : Type} [Fintype κ]

theorem GlobalTheory.Mem.UnipCocompact.mem_raise_fam (hm : ∀ x y, st (x * y) = st y * st x) (hi : ∀ x, st (st x) = x) {u : κ → S}
    (he : CompleteOrthogonalIdempotents (fam st u)) {d : κ → ℕ} {M : ℕ} (hd : ∀ j, d j < M) (x : S) :
    x ∈ raise (fam st u) (wt d M) 0 ↔ (1 - ∑ j, u j) * x * (1 - st (∑ j, u j)) = 0 ∧
      (∀ i j, d i ≤ d j → u j * x * u i = 0) ∧ ∀ i j, d i ≤ d j → u j * st x * u i = 0 := by sorry
