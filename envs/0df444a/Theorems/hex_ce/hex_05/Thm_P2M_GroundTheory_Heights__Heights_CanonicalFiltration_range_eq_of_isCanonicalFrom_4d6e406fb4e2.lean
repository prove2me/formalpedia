-- Prove2me | Theorems.hex_ce.hex_05.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_range_eq_of_isCanonicalFrom_4d6e406fb4e2
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_range_eq_of_isCanonicalFrom_4d6e406fb4e2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:43:02.380137+00:00
-- url     : https://prove2.me/theorems/ce050ddc-59c3-572b-8402-a4db912d9867
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration range eq of is Canonical From 4d6e406fb4e2: P2 M Ground Theory Heights  Heights Canonical Filtration range eq of is Canonical From 4d6e406fb4e2
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration range eq of is Canonical From 4d6e406fb4e2 construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration range eq of is Canonical From 4d6e406fb4e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L369-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L369-L399

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_range_eq_of_isCanonicalFrom_4d6e406fb4e2 (hsub : DegreeSupInf.Statement) (F : Submodule (𝓞 K) E.carrier) :
    ∀ {m m' : ℕ} {f : Fin (m + 1) → Submodule (𝓞 K) E.carrier}
      {f' : Fin (m' + 1) → Submodule (𝓞 K) E.carrier},
      IsCanonicalFrom E F f → IsCanonicalFrom E F f' → Set.range f = Set.range f' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«range_eq_of_isCanonicalFrom» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_range_eq_of_isCanonicalFrom_4d6e406fb4e2
