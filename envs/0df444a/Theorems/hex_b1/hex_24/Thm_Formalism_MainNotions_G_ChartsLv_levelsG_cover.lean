-- Prove2me | Theorems.hex_b1.hex_24.Thm_Formalism_MainNotions_G_ChartsLv_levelsG_cover
-- name    : Formalism.MainNotions.G.ChartsLv.levelsG_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:26:46.022439+00:00
-- url     : https://prove2.me/theorems/b1246307-5cb9-50f8-8cba-f112340c265d
-- title:
--   Charts Lv: levels G cover
-- statement:
--   The Charts Lv construction uses the levels G cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BaseLevels/LevelsGEmpty.lean#L146-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BaseLevels/LevelsGEmpty.lean#L146-L153

import Definitions.hex_c4.hex_b7.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevelsOfChChartsCover
import Definitions.hex_c8.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_BaseLevels_LevelsGEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.L2.G
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
  {L : ColLevel R F E sp gp C A clsLat} {p : ℕ} {G : GAtP p}
variable (X : Formalism.L2.Herm.GLevTie L G) (Fl : Fills G) (M : ℕ) (Nj : ℕ → ℕ)
    (hN : ∀ i, i < M → G.P.m + (i + 1) * (Fl.t + 1) + 1 = Nj i) (Ch : ∀ i, i < M → Type) [∀ i h, Finite (Ch i h)]
    (St : ∀ i (h : i < M), Ch i h → ChartG X (Nj i))

theorem Formalism.MainNotions.G.ChartsLv.levelsG_cover (i : ℕ) (hi : i < M) :
    ChartsCover (levelsG X Fl M Nj hN Ch St) i (fun (β : Ch i hi) (a : (St i hi β).comp) => ⟨hi, β, a⟩) := by sorry
