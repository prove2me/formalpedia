-- Prove2me | Theorems.hex_94.hex_2c.Thm_Formalism_MainNotions_G_symbolGeneratorData_md_geR_mono
-- name    : Formalism.MainNotions.G.symbolGeneratorData.md_geR_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:56:15.545571+00:00
-- url     : https://prove2.me/theorems/942c3bca-3c13-5b66-90c5-2d23b302bc05
-- title:
--   symbol Generator Data: md ge R mono
-- statement:
--   The symbol Generator Data construction uses the md ge R mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L157-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean#L157-L167

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {O : Type} [CommRing O] [IsDomain O] {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.symbolGeneratorData.md_geR_mono {v v' : WithTop ℤ} (h : v ≤ v') {t : ℝ} (hv : geR v t) : geR v' t := by sorry
