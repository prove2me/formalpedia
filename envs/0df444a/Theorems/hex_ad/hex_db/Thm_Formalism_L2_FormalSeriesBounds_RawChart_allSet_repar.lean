-- Prove2me | Theorems.hex_ad.hex_db.Thm_Formalism_L2_FormalSeriesBounds_RawChart_allSet_repar
-- name    : Formalism.L2.FormalSeriesBounds.RawChart.allSet_repar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:54:43.440258+00:00
-- url     : https://prove2.me/theorems/addb6051-9104-572a-9ff5-db74262436bc
-- title:
--   Raw Chart: all Set repar
-- statement:
--   The Raw Chart construction uses the all Set repar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePAllOps.lean#L58-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePAllOps.lean#L58-L82

import Definitions.hex_e4.hex_44.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllSet
import Definitions.hex_68.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimTy
import Definitions.hex_7f.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllOps
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_57.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_subst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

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
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ RowTiePE0
variable {C : Type} [Field C]
open Formalism.L2.FormalSeriesBounds.RawChart
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] (X : RawChart C d I κ)

theorem Formalism.L2.FormalSeriesBounds.RawChart.allSet_repar {V : VF C} {g : Fin 2} (τ : PowerSeries C) (hτ : PowerSeries.constantCoeff τ = 0)
    (hint : ∀ f : PowerSeries C, (∀ n, V.Ge 0 (PowerSeries.coeff n f)) →
      ∀ n, V.Ge 0 (PowerSeries.coeff n (PowerSeries.subst τ f)))
    {x x' : ℕ → I g ⊕ JJ I g → C} (hx : x ∈ X.AllSet V g)
    (hxx : ∀ n, PowerSeries.mk (fun m => x' m n) = PowerSeries.subst τ (PowerSeries.mk fun m => x m n)) :
    x' ∈ X.AllSet V g := by sorry
