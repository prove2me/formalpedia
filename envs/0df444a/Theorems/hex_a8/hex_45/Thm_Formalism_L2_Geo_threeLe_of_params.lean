-- Prove2me | Theorems.hex_a8.hex_45.Thm_Formalism_L2_Geo_threeLe_of_params
-- name    : Formalism.L2.Geo.threeLe_of_params
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:17:17.759544+00:00
-- url     : https://prove2.me/theorems/a845b50d-efee-52d5-8e48-c8d0d172c8ee
-- title:
--   Geo: three Le of params
-- statement:
--   The Geo construction uses the three Le of params property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/FlagIntegralKillsPowerSums.lean#L276-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/FlagIntegralKillsPowerSums.lean#L276-L283

import Definitions.hex_63.hex_97.Def_Formalism_WeightedDeltaMeans_LowerBoundLinearPower
import Definitions.hex_77.hex_05.Def_Formalism_WeightedDeltaMeans_LogBaseHeightBound
import Definitions.hex_0c.hex_2f.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_StThmB
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_4b.hex_18.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_FlagIntegralKillsPowerSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions MvPolynomial Filter Topology Finset
open Formalism Formalism.L2 Formalism.L2.Geo
open Formalism.ShimuraLimitIdentity (Pol Sh Tot psumAt Kills)
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg} {w : Dat D Lev}

theorem Formalism.L2.Geo.threeLe_of_params {L : SizeData₂ D} (P : ParameterChoice' D L) (w : Dat D Lev) (i : ℕ) (hi : 1 ≤ i)
    (hN : w.N = D.R.r) (hj : w.j = (D.R.sigW i).1) : 3 * (w.N - w.j) + 1 ≤ w.N := by sorry
