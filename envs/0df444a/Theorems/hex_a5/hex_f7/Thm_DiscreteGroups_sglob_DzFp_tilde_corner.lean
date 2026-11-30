-- Prove2me | Theorems.hex_a5.hex_f7.Thm_DiscreteGroups_sglob_DzFp_tilde_corner
-- name    : DiscreteGroups.sglob.DzFp.tilde_corner
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:51:49.504551+00:00
-- url     : https://prove2.me/theorems/a5f72190-0024-5076-a3b0-94af3989094a
-- title:
--   Dz Fp: tilde corner
-- statement:
--   The Dz Fp construction uses the tilde corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L35-L38

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {R : Type} [CommRing R]

theorem DiscreteGroups.sglob.DzFp.tilde_corner {m : ℕ} (y : GL (Fin m) R) :
    tilde (corner y) = longElt (m + 1) R * corner (longElt m R) * corner (tilde y) := by sorry
