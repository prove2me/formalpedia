-- Prove2me | Theorems.hex_a2.hex_27.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_map_ycond
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.map_ycond
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:52:04.06549+00:00
-- url     : https://prove2.me/theorems/a227490c-aaf0-57ec-bb4d-58d65d1b2e74
-- title:
--   Symmetric Form Blocks: map ycond
-- statement:
--   The Symmetric Form Blocks construction uses the map ycond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH2BaseChange.lean#L43-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH2BaseChange.lean#L43-L71

import Definitions.hex_b9.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH1BaseChange
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (ι : ℚ_[p] →+* KK O)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.map_ycond {N r : ℕ} [NeZero r] (LL : ChainLetters N) (j : ℕ) (Mt : WithTop ℤ)
    (y : MvPolynomial (Fin N × Fin r) ℚ_[p]) (hy : y ∈ Formalism.GM.M.YCond p (r := r) (gmL LL) j Mt) :
    map ι y ∈ Formalism.MainNotions.G.YCond (KK O) (r := r) LL j Mt := by sorry
