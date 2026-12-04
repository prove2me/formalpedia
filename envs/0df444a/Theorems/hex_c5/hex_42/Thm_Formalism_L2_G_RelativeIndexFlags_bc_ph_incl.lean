-- Prove2me | Theorems.hex_c5.hex_42.Thm_Formalism_L2_G_RelativeIndexFlags_bc_ph_incl
-- name    : Formalism.L2.G.RelativeIndexFlags.bc_ph_incl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:09:23.554157+00:00
-- url     : https://prove2.me/theorems/c5420afa-ae65-5ffb-9fc2-14f7ebf9c40e
-- title:
--   Relative Index Flags: bc ph incl
-- statement:
--   The Relative Index Flags construction uses the bc ph incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/GramInvIntV.lean#L161-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/GramInvIntV.lean#L161-L164

import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {p : ℕ} {G : GAtP p} (A : LocAt F E n G)

theorem Formalism.L2.G.RelativeIndexFlags.bc_ph_incl (v : Fin G.P.nV) (γ : GL (Fin n) E) :
    bc (A.ph v) (bc (prV (E := E) (A.pl v).1) (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ)) = bc (A.phE v) γ := by sorry
