-- Prove2me | Theorems.hex_6c.hex_f7.Thm_Formalism_L2_Col_ookEntB_joinX
-- name    : Formalism.L2.Col.ookEntB_joinX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:53:37.331526+00:00
-- url     : https://prove2.me/theorems/6cf75965-9f5a-5424-a8a7-1172e7b08623
-- title:
--   Col: ook Ent B join X
-- statement:
--   The Col construction uses the ook Ent B join X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneOkL.lean#L188-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOneOkL.lean#L188-L208

import Definitions.hex_0a.hex_77.Def_Formalism_LocalToGlobal_Columns_OcbPhiFIdxFPos
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_Columns_ChainOneOkL
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.ookEntB_joinX (q : ℕ) {k₀ n' c' n c : ℕ} (hc' : c' = 1) (hc : c = 0) (hk : k₀ ≤ n') (x₀ : HomE E n' n) (y' : Sp E n)
    {p s : ℕ} (hp : p < n) (hs : s < n') :
    LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) (joinCol (c' := c') (c := c) x₀ y') p (LocE.fPos k₀ c' n' s) =
      x₀ (Pi.single ⟨s, hs⟩ 1) ⟨p, hp⟩ := by sorry
