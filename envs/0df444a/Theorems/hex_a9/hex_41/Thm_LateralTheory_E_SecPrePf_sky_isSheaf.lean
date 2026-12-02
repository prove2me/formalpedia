-- Prove2me | Theorems.hex_a9.hex_41.Thm_LateralTheory_E_SecPrePf_sky_isSheaf
-- name    : LateralTheory.E.SecPrePf.sky_isSheaf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:42:05.547448+00:00
-- url     : https://prove2.me/theorems/a94113f8-b1b6-54af-94ac-441804f72053
-- title:
--   Sec Pre Pf: sky is Sheaf
-- statement:
--   The Sec Pre Pf construction uses the sky is Sheaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecPrePf.lean#L44-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecPrePf.lean#L44-L64

import Definitions.hex_16.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_SHEqvPf
import Definitions.hex_41.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_SecPrePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.E LateralTheory.E.SecPrePf
open LateralTheory.E.t_E3Cut
variable {R : Type} [CommRing R]

theorem LateralTheory.E.SecPrePf.sky_isSheaf (U : Scheme.{0})
    (hU : ∀ {V : Scheme.{0}} (h : U ⟶ V) (S : Sieve V), S ∈ Scheme.etaleTopology V → S.arrows h)
    (N : ModuleCat.{1} (ULift.{1} R)) : Presheaf.IsSheaf Scheme.etaleTopology (sky U N) := by sorry
