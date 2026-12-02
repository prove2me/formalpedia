-- Prove2me | Theorems.hex_81.hex_9b.Thm_LateralTheory_E_TruncationKernel_exists_fgt_eq_of_pull_eq_zero
-- name    : LateralTheory.E.TruncationKernel.exists_fgt_eq_of_pull_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T15:54:50.561076+00:00
-- url     : https://prove2.me/theorems/819b5fae-75d6-5cd8-b6db-ab549f1a442b
-- title:
--   Truncation Kernel: exists fgt eq of pull eq zero
-- statement:
--   The Truncation Kernel construction uses the exists fgt eq of pull eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncKerPf.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncKerPf.lean#L29-L40

import Definitions.hex_c2.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_KerLocPf
import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Definitions.hex_7d.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_TruncKerPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.TruncationKernel

theorem LateralTheory.E.TruncationKernel.exists_fgt_eq_of_pull_eq_zero : ∀ (R : Type) [CommRing R] (F : Shv R) {U E : Spc} (f : U ⟶ E) (n : ℤ) (x : H R E F n),
  pull R f F n x = 0 → ∃ y : Hrel R f F n, fgt R f F n y = x := by sorry
