-- Prove2me | Theorems.hex_c9.hex_38.Thm_GlobalTheory_BplusDescent_Glue_eventually_mem
-- name    : GlobalTheory.BplusDescent.Glue.eventually_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:28:10.385567+00:00
-- url     : https://prove2.me/theorems/c9389405-b989-5284-8c8b-52fa3ccd5cae
-- title:
--   Glue: eventually mem
-- statement:
--   The Glue construction uses the eventually mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSplittingGluesOnCover.lean#L22-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSplittingGluesOnCover.lean#L22-L41

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_94.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsTop
import Definitions.hex_a5.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSplittingGluesOnCover
import Theorems.hex_40.hex_f0.Thm_GlobalTheory_ExtendLineBundle_eventually_mem
import Theorems.hex_f1.hex_d0.Thm_GlobalTheory_RelExp_HolAt_eventually_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent
open GlobalTheory GlobalTheory.BplusDescent GlobalTheory.BplusDescent.Glue
variable {R R' K : Type} [CommRing R] [CommRing R'] [CommRing K]

theorem GlobalTheory.BplusDescent.Glue.eventually_mem {h : ℕ} (ι : R →+* K) (ι' : R' →+* K) (ρ : R →+* R') (hρ : ∀ x, ι' (ρ x) = ι x) (a : R)
    (hloc : ∀ x : R', ∃ (N : ℕ) (r : R), ι r = ι a ^ N * ι' x) (L : Submodule R (Fin h → R)) (v : Fin h → R')
    (hv : v ∈ Submodule.span R' ((fun (w : Fin h → R) i => ρ (w i)) '' (L : Set (Fin h → R)))) :
    ∀ᶠ N in Filter.atTop, ∃ w ∈ L, ∀ i, ι (w i) = ι a ^ N * ι' (v i) := by sorry
