-- Prove2me | Theorems.hex_56.hex_a8.Thm_GlobalTheory_LocGL_SqIntBridge_isLocallyConstant_orbit
-- name    : GlobalTheory.LocGL.SqIntBridge.isLocallyConstant_orbit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:36:34.450958+00:00
-- url     : https://prove2.me/theorems/56a85a79-ba21-57fa-a135-834bf25b4d7a
-- title:
--   Sq Int Bridge: is Locally Constant orbit
-- statement:
--   The Sq Int Bridge construction uses the is Locally Constant orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSqIntCoeffOfIsSquareIntegrable.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSqIntCoeffOfIsSquareIntegrable.lean#L40-L46

import Mathlib
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
import Definitions.hex_48.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__SquareIntegrableSegment_bbefeb6d10c2f3c2
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_90.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSqIntCoeffOfIsSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL MeasureTheory
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.SqIntBridge
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V] {N : ℕ} {π : Representation ℂ (GL (Fin N) k) V}
omit [ValuativeRel k]

theorem GlobalTheory.LocGL.SqIntBridge.isLocallyConstant_orbit [IsTopologicalRing k] (hs : IsSmooth π) (v : V) :
    IsLocallyConstant fun g : GL (Fin N) k => π g v := by sorry
