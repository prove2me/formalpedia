-- Prove2me | Theorems.hex_ae.hex_ce.Thm_GlobalTheory_UnramExt_mem_smul_top_iff_repr
-- name    : GlobalTheory.UnramExt.mem_smul_top_iff_repr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:44:55.869994+00:00
-- url     : https://prove2.me/theorems/aece0897-f9e1-419f-a959-ffda7ac9e393
-- title:
--   Unram Ext: mem smul top iff repr
-- statement:
--   The Unram Ext construction uses the mem smul top iff repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDvrResidueLiftIrreducible.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDvrResidueLiftIrreducible.lean#L7-L19

import Mathlib
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_dd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrResidueLiftIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.LN Polynomial
open GlobalTheory GlobalTheory.UnramExt

theorem GlobalTheory.UnramExt.mem_smul_top_iff_repr {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] (b : Module.Basis ι R M) (I : Ideal R) (x : M) :
    x ∈ (I • ⊤ : Submodule R M) ↔ ∀ i, b.repr x i ∈ I := by sorry
