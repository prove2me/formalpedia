-- Prove2me | Theorems.hex_85.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VS_GImg_add
-- name    : Formalism.L2.FormalSeriesBounds.VS.GImg.add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:12:59.684341+00:00
-- url     : https://prove2.me/theorems/85e3ba03-12d7-4941-b789-af04ce75fe00
-- title:
--   GImg: add
-- statement:
--   The GImg construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsCg.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsCg.lean#L114-L120

import Definitions.hex_8a.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsDef
import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Theorems.hex_bc.hex_94.Thm_Formalism_BaseCaseIdentities_HasWt_add
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_e1.hex_8d.Thm_Formalism_L2_FormalSeriesBounds_VP_GoodPt_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  {σ τ : Type} [Finite σ]
variable {A : σ → MvPowerSeries τ C} (hA : ∀ s, MvPowerSeries.constantCoeff (A s) = 0)
include hA
variable (Y : FBChart C V O dd)

theorem Formalism.L2.FormalSeriesBounds.VS.GImg.add {a b : Fin dd → MvPowerSeries τ C} (ha : GImg V A a) (hb : GImg V A b) :
    GImg V A (VP.addAt Y a b) := by sorry
