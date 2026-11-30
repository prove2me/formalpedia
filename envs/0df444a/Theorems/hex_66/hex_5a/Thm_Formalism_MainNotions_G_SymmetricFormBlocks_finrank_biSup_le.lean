-- Prove2me | Theorems.hex_66.hex_5a.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_finrank_biSup_le
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.finrank_biSup_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:48:09.464535+00:00
-- url     : https://prove2.me/theorems/665abec2-5e14-5228-90ea-8e13c77c1ffc
-- title:
--   Symmetric Form Blocks: finrank bi Sup le
-- statement:
--   The Symmetric Form Blocks construction uses the finrank bi Sup le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/FinrankSpanImageLe.lean#L74-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/FinrankSpanImageLe.lean#L74-L88

import Definitions.hex_f0.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankEqSpanGen
import Definitions.hex_40.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankSpanImageLe
import Theorems.hex_ad.hex_b7.Thm_Formalism_CountingSumsFrames_TO_finrank_biSup_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.CountingStatementReduction
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.SymmetricFormBlocks.finrank_biSup_le {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] (U : ι → Submodule K V)
    (s : Finset ι) (hU : ∀ i ∈ s, FiniteDimensional K (U i)) :
    FiniteDimensional K (⨆ i ∈ s, U i : Submodule K V) ∧
      Module.finrank K (⨆ i ∈ s, U i : Submodule K V) ≤ ∑ i ∈ s, Module.finrank K (U i) := by sorry
