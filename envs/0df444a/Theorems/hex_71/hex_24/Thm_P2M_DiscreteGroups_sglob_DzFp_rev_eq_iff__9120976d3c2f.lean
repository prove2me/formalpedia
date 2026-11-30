-- Prove2me | Theorems.hex_71.hex_24.Thm_P2M_DiscreteGroups_sglob_DzFp_rev_eq_iff__9120976d3c2f
-- name    : P2M_DiscreteGroups_sglob_DzFp_rev_eq_iff__9120976d3c2f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:49:00.204178+00:00
-- url     : https://prove2.me/theorems/71249faf-8c6c-5bcd-8f63-e989ba1917ca
-- title:
--   P2 M Discrete Groups sglob Dz Fp rev eq iff  9120976d3c2f: P2 M Discrete Groups sglob Dz Fp rev eq iff  9120976d3c2f
-- statement:
--   The P2 M Discrete Groups sglob Dz Fp rev eq iff  9120976d3c2f construction uses the P2 M Discrete Groups sglob Dz Fp rev eq iff  9120976d3c2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpMat.lean#L40-L41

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

theorem P2M_DiscreteGroups_sglob_DzFp_rev_eq_iff__9120976d3c2f {n : ℕ} (i j : Fin n) : i = j.rev ↔ j = i.rev := by sorry

alias «DiscreteGroups».«sglob».«DzFp».«rev_eq_iff'» := P2M_DiscreteGroups_sglob_DzFp_rev_eq_iff__9120976d3c2f
