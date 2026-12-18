-- Prove2me | Theorems.hex_97.hex_57.Thm_Formalism_L2_DIV_LvlWire_closed_lvl
-- name    : Formalism.L2.DIV.LvlWire.closed_lvl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:08:54.747722+00:00
-- url     : https://prove2.me/theorems/97571097-1a24-5264-af31-b20ff9dcc666
-- title:
--   Lvl Wire: closed lvl
-- statement:
--   The Lvl Wire construction uses the closed lvl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/NoColumnCase/LvlWire.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/NoColumnCase/LvlWire.lean#L82-L89

import Definitions.hex_5a.hex_bc.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HhOfInputs
import Definitions.hex_0b.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfBranchIdentitiesAndMultiplicity
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Definitions.hex_f7.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_HeckeRamifiedZeroAll
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_87.hex_0d.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_NoColumnCase_LvlWire
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LvlWire
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT
variable {eps : ℝ}

theorem Formalism.L2.DIV.LvlWire.closed_lvl {𝒜 : FamClass} (sel : Formalism.L2.TSel 𝒜)
    (hχ : Closed (Formalism.L2.Top3.D3 3 𝒜) fun Fm _ => ∀ hc : Formalism.L2.Top3.D3 3 𝒜 Fm, ∃ x0 : ℝ,
      ∀ x (hx : Fm.x1 < x) (h : (sel Fm (Formalism.L2.Top3.d3_a hc)).1 ≤ x), x0 ≤ x →
        ∀ (i : Fm.Ix x) u, ChiFin0 (((sel Fm (Formalism.L2.Top3.d3_a hc)).2 x hx h i).T.cols.forms u)) :
    Closed (Formalism.L2.Top3.D3 3 𝒜) fun Fm _ => J.LvlF Fm ∧ NuFullF Fm ∧ J.MuRank Fm := by sorry
