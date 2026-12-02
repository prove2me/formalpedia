-- Prove2me | Theorems.hex_cf.hex_b7.Thm_Formalism_L2_G_Model_extO_col
-- name    : Formalism.L2.G.Model.extO_col
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:42:26.479911+00:00
-- url     : https://prove2.me/theorems/cfb76681-d190-587b-8304-e2461381cc80
-- title:
--   Model: ext O col
-- statement:
--   The Model construction uses the ext O col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/EdgeLatOfG.lean#L130-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/EdgeLatOfG.lean#L130-L170

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_e6.hex_45.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_EdgeLatOfG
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}

theorem Formalism.L2.G.Model.extO_col (h : HidaSetting p n' W Qq O Kf ι σ j w) (m : ℕ) (s : ℕ)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) : extO O ι σ s (colSpan W g) = colSpan O (la_tw ι σ s g) := by sorry
