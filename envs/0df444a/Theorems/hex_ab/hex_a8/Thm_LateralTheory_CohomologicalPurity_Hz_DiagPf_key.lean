-- Prove2me | Theorems.hex_ab.hex_a8.Thm_LateralTheory_CohomologicalPurity_Hz_DiagPf_key
-- name    : LateralTheory.CohomologicalPurity.Hz.DiagPf.key
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:44:38.314022+00:00
-- url     : https://prove2.me/theorems/aba8c79b-4861-58fe-828d-8d9975bff4ce
-- title:
--   Diag Pf: key
-- statement:
--   The Diag Pf construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiagPf.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiagPf.lean#L35-L49

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_f7.hex_e5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiagPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz LateralTheory.CohomologicalPurity.Hz.DiagPf
variable {A : Type} [CommRing A] (I : Ideal A)
variable {I}

theorem LateralTheory.CohomologicalPurity.Hz.DiagPf.key (hC : LeafComp) {T : Type} [CommRing T] (φ : A →+* T) (h : Good φ I) :
    ∃ (X : Obj I) (ρ : T →+* X.Q), ρ.comp φ = X.s := by sorry
