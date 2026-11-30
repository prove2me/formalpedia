-- Prove2me | Theorems.hex_6c.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_isCanonicalFrom_cons_df159cd97ce1
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_isCanonicalFrom_cons_df159cd97ce1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:33:39.736137+00:00
-- url     : https://prove2.me/theorems/6ca8c40e-1633-55e3-9103-4a2a1215088c
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration is Canonical From cons df159cd97ce1: P2 M Ground Theory Heights  Heights Canonical Filtration is Canonical From cons df159cd97ce1
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration is Canonical From cons df159cd97ce1 construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration is Canonical From cons df159cd97ce1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L236-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L236-L289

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

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_isCanonicalFrom_cons_df159cd97ce1 {F G : Submodule (𝓞 K) E.carrier} {m : ℕ}
    {g : Fin (m + 1) → Submodule (𝓞 K) E.carrier} (hF : E.Saturated F) (hFG : F < G)
    (hmax : ∀ H, F < H → E.relSlope F H ≤ E.relSlope F G)
    (hlarge : ∀ H, F < H → E.relSlope F H = E.relSlope F G → H ≤ G)
    (hg : IsCanonicalFrom E G g) :
    IsCanonicalFrom E F (Fin.cons F g : Fin (m + 2) → Submodule (𝓞 K) E.carrier) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«isCanonicalFrom_cons» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_isCanonicalFrom_cons_df159cd97ce1
