-- Prove2me | Theorems.hex_c5.hex_13.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CuspSectionNorms_isCuspSec_iff_of_finite
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CuspSectionNorms.isCuspSec_iff_of_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T12:06:45.914948+00:00
-- url     : https://prove2.me/theorems/c513cea4-c460-5978-9eff-0ffab607d41c
-- title:
--   Cusp Section Norms: is Cusp Sec iff of finite
-- statement:
--   The Cusp Section Norms construction uses the is Cusp Sec iff of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/CuspSectionNorms.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/CuspSectionNorms.lean#L71-L76

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_91.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CuspSectionNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CuspSectionNorms
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open scoped ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {ι : Type}

theorem GlobalTheory.IndefiniteRowSideFullHecke.CuspSectionNorms.isCuspSec_iff_of_finite [Finite ι] {X : ι → Data E r} (la : FamWt X) (F : Fn X) :
    IsCuspSec la F ↔ ∀ c, F c ∈ (X c).SS (la c) := by sorry
