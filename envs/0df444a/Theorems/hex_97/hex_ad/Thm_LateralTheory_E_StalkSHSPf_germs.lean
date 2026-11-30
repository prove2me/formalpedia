-- Prove2me | Theorems.hex_97.hex_ad.Thm_LateralTheory_E_StalkSHSPf_germs
-- name    : LateralTheory.E.StalkSHSPf.germs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:54.44614+00:00
-- url     : https://prove2.me/theorems/97ad82a8-303a-54bc-b22b-34f0f605fffd
-- title:
--   Stalk SHSPf: germs
-- statement:
--   The Stalk SHSPf construction uses the germs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkSHSPf.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkSHSPf.lean#L8-L29

import Definitions.hex_0a.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibStalkPf
import Definitions.hex_fa.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_StalkSHSPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial LateralTheory.E.t_E2Cut LateralTheory.E.FibStalkPf
open LateralTheory LateralTheory.E LateralTheory.E.StalkSHSPf

theorem LateralTheory.E.StalkSHSPf.germs (S : Scheme.{0}) (x : S) (c : ℕ → S.presheaf.stalk x) (s : Finset ℕ) :
    ∃ (U : S.Opens) (_ : IsAffineOpen U) (hx : x ∈ U) (f : ℕ → Γ(S, U)),
      ∀ i ∈ s, (S.presheaf.germ U x hx).hom (f i) = c i := by sorry
