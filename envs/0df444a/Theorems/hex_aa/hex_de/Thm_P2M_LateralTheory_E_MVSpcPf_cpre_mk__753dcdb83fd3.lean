-- Prove2me | Theorems.hex_aa.hex_de.Thm_P2M_LateralTheory_E_MVSpcPf_cpre_mk__753dcdb83fd3
-- name    : P2M_LateralTheory_E_MVSpcPf_cpre_mk__753dcdb83fd3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:08.927739+00:00
-- url     : https://prove2.me/theorems/aade8a45-942a-5100-b4a7-af4ecbed7258
-- title:
--   P2 M Lateral Theory E MVSpc Pf cpre mk  753dcdb83fd3: P2 M Lateral Theory E MVSpc Pf cpre mk  753dcdb83fd3
-- statement:
--   The P2 M Lateral Theory E MVSpc Pf cpre mk  753dcdb83fd3 construction uses the P2 M Lateral Theory E MVSpc Pf cpre mk  753dcdb83fd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MVSpcPf.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MVSpcPf.lean#L38-L41

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_92.hex_14.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainShortExactSequenceHolds
import Definitions.hex_b4.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_MVSpcPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MVSpcPf
variable {R : Type} [CommRing R] {I : Cx R}

theorem P2M_LateralTheory_E_MVSpcPf_cpre_mk__753dcdb83fd3 {K L : Cx R} (φ : K ⟶ L) {m : ℤ} (z : Cocycle L I m) :
    cpre (Cocycle.ofHom φ) I m m (zero_add m) (CohomologyClass.mk z) =
      CohomologyClass.mk (Cocycle.mk (pc φ z.1) (m + 1) rfl (by rw [pc_δ, Cocycle.δ_eq_zero, pc, Cochain.comp_zero])) := by sorry

alias «LateralTheory».«E».«MVSpcPf».«cpre_mk'» := P2M_LateralTheory_E_MVSpcPf_cpre_mk__753dcdb83fd3
