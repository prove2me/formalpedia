-- Prove2me | Theorems.hex_4a.hex_52.Thm_PI_RepsIndep_Tr_cntZ_map
-- name    : PI.RepsIndep.Tr.cntZ_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:48:20.957109+00:00
-- url     : https://prove2.me/theorems/4a52d9b0-5241-5d16-97c2-e5bd77746e83
-- title:
--   Tr: cnt Z map
-- statement:
--   The Tr construction uses the cnt Z map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/FrameOKMap.lean#L72-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/FrameOKMap.lean#L72-L94

import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
import Definitions.hex_c8.hex_e5.Def_Formalism_PeriodIntegrals_RepsIndep
import Definitions.hex_58.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_FrameOKMap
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.UniformConstantsAndStatements
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem PI.RepsIndep.Tr.cntZ_map {T : D.host.E} (T' : D.host.E) {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (Λ : Cnt.LatV D) (F : LFlag (Lat.hS D) D.R.rS T) (Z : Cnt.GramM D) :
    cntZ D T' (Formalism.HermitianLatticesTheory.gmap γ Λ) (mapL γ hγ F) Z = cntZ D T' Λ F Z := by sorry
