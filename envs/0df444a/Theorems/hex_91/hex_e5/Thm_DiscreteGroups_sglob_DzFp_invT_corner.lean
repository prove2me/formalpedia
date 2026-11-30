-- Prove2me | Theorems.hex_91.hex_e5.Thm_DiscreteGroups_sglob_DzFp_invT_corner
-- name    : DiscreteGroups.sglob.DzFp.invT_corner
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:52:38.20831+00:00
-- url     : https://prove2.me/theorems/91e51d34-5138-5465-852d-4784a601294e
-- title:
--   Dz Fp: inv T corner
-- statement:
--   The Dz Fp construction uses the inv T corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L21-L33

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

theorem DiscreteGroups.sglob.DzFp.invT_corner {m : ℕ} (y : GL (Fin m) R) :
    GlobalTheory.CuspRep.invT (m + 1) R (corner y) = corner (GlobalTheory.CuspRep.invT m R y) := by sorry
