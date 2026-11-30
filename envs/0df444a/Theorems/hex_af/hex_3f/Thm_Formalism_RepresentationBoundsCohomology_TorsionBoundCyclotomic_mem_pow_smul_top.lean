-- Prove2me | Theorems.hex_af.hex_3f.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_mem_pow_smul_top
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.mem_pow_smul_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:58:43.915905+00:00
-- url     : https://prove2.me/theorems/af3f60d5-e61a-4095-9c6e-886063623c3c
-- title:
--   Torsion Bound Cyclotomic: mem pow smul top
-- statement:
--   The Torsion Bound Cyclotomic construction uses the mem pow smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/Complete.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/Complete.lean#L7-L14

import Definitions.hex_36.hex_d0.Def_Formalism_WachLatticeTwists_HodgeTateChains_Statement
import Definitions.hex_ea.hex_af.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_Complete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.mem_pow_smul_top {R : Type} [CommRing R] {Xm : Type} [AddCommGroup Xm] [Module R Xm] (ϖ : R)
    (n : ℕ) (x : Xm) :
    x ∈ ((Ideal.span {ϖ}) ^ n • (⊤ : Submodule R Xm)) ↔ ∃ y, x = ϖ ^ n • y := by sorry
