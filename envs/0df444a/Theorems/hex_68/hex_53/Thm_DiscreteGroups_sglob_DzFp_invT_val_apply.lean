-- Prove2me | Theorems.hex_68.hex_53.Thm_DiscreteGroups_sglob_DzFp_invT_val_apply
-- name    : DiscreteGroups.sglob.DzFp.invT_val_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:49:00.287248+00:00
-- url     : https://prove2.me/theorems/68539b47-4bfe-5235-a277-afa7110f14a4
-- title:
--   Dz Fp: inv T val apply
-- statement:
--   The Dz Fp construction uses the inv T val apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L17-L19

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

theorem DiscreteGroups.sglob.DzFp.invT_val_apply {n : ℕ} (z : GL (Fin n) R) (i j : Fin n) :
    ((GlobalTheory.CuspRep.invT n R z : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) i j =
      ((z⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) j i := by sorry
