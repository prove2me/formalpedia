-- Prove2me | Theorems.hex_d3.hex_06.Thm_P2M_Formalism_L2_G_Cmp_localComponent_apply__d2a02488885a
-- name    : P2M_Formalism_L2_G_Cmp_localComponent_apply__d2a02488885a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:05:30.929573+00:00
-- url     : https://prove2.me/theorems/d306c43e-5d7e-4441-b26e-006e80d3e309
-- title:
--   P2 M Formalism L2 G Cmp local Component apply  d2a02488885a: P2 M Formalism L2 G Cmp local Component apply  d2a02488885a
-- statement:
--   The P2 M Formalism L2 G Cmp local Component apply  d2a02488885a construction uses the P2 M Formalism L2 G Cmp local Component apply  d2a02488885a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/YvRatOfValRat.lean#L110-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/YvRatOfValRat.lean#L110-L110

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) (α : Type) {LL : Type} [Field LL] (e : LL →+* Kf)

theorem P2M_Formalism_L2_G_Cmp_localComponent_apply__d2a02488885a (i : α) (L : P.Tup) (m) (F : FnP P α) : evP P α (i, L, m) F = coeff m (F i L) := by sorry

alias «Formalism».«L2».«G».«Cmp».«localComponent_apply₂» := P2M_Formalism_L2_G_Cmp_localComponent_apply__d2a02488885a
