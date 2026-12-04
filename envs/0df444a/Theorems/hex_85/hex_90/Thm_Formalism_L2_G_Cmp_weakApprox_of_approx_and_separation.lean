-- Prove2me | Theorems.hex_85.hex_90.Thm_Formalism_L2_G_Cmp_weakApprox_of_approx_and_separation
-- name    : Formalism.L2.G.Cmp.weakApprox_of_approx_and_separation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:12.857756+00:00
-- url     : https://prove2.me/theorems/8590be9a-314b-5eac-9e4d-00f99225487e
-- title:
--   Cmp: weak Approx of approx and separation
-- statement:
--   The Cmp construction uses the weak Approx of approx and separation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/WeakApproxPI.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/WeakApproxPI.lean#L21-L30

import Definitions.hex_8b.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WeakApproxDVR
import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
import Definitions.hex_dc.hex_4f.Def_Formalism_PeriodIntegrals_WeakApproxDVR
import Definitions.hex_71.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_WeakApproxPI
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G

theorem Formalism.L2.G.Cmp.weakApprox_of_approx_and_separation {p : ℕ} (G : GAtP p) {E : Type} [Field E]
    (iw : ∀ v : Fin G.P.nV, E →+* G.P.Qq v)
    (hfr : ∀ v, IsFractionRing (G.P.W v) (G.P.Qq v))
    (hp : ∀ v, (p : G.P.Qq v) ≠ 0) (hpu : ∀ v, ¬ IsUnit (p : G.P.W v))
    (hden : ∀ v (x : G.P.Qq v) (N : ℕ), ∃ a : E, ∃ c : G.P.W v,
      iw v a = x + (p : G.P.Qq v) ^ N * algebraMap (G.P.W v) (G.P.Qq v) c)
    (hdist : ∀ v v', v ≠ v' → ∃ a : E, iw v a ∈ Set.range (algebraMap (G.P.W v) (G.P.Qq v)) ∧
      iw v' a ∉ Set.range (algebraMap (G.P.W v') (G.P.Qq v'))) :
    Formalism.L2.G.Cmp.WeakApprox G iw := by sorry
