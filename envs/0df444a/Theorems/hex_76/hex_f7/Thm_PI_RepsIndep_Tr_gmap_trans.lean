-- Prove2me | Theorems.hex_76.hex_f7.Thm_PI_RepsIndep_Tr_gmap_trans
-- name    : PI.RepsIndep.Tr.gmap_trans
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:48:22.248161+00:00
-- url     : https://prove2.me/theorems/76f736b8-4325-5044-82a1-296f667d8dbf
-- title:
--   Tr: gmap trans
-- statement:
--   The Tr construction uses the gmap trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/IsFixedConvMap.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/IsFixedConvMap.lean#L112-L115

import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.RepsIndep.Tr.gmap_trans (a b : S.V ≃ₗ[E] S.V) (L : Submodule (𝓞 E) S.V) :
    Formalism.HermitianLatticesTheory.gmap (a.trans b) L = Formalism.HermitianLatticesTheory.gmap b (Formalism.HermitianLatticesTheory.gmap a L) := by sorry
