-- Prove2me | Theorems.hex_6e.hex_53.Thm_GlobalTheory_UnramExt_isAdicComplete_of_finite_basis
-- name    : GlobalTheory.UnramExt.isAdicComplete_of_finite_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:47:12.535888+00:00
-- url     : https://prove2.me/theorems/6e5377a0-2328-5446-af63-72b14b2cde5e
-- title:
--   Unram Ext: is Adic Complete of finite basis
-- statement:
--   The Unram Ext construction uses the is Adic Complete of finite basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDvrResidueLiftIrreducible.lean#L21-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDvrResidueLiftIrreducible.lean#L21-L58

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

theorem GlobalTheory.UnramExt.isAdicComplete_of_finite_basis {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Fintype ι] (b : Module.Basis ι R M) (I : Ideal R) [hI : IsAdicComplete I R] :
    IsAdicComplete I M := by sorry
