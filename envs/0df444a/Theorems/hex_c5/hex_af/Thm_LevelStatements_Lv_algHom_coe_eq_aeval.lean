-- Prove2me | Theorems.hex_c5.hex_af.Thm_LevelStatements_Lv_algHom_coe_eq_aeval
-- name    : LevelStatements.Lv.algHom_coe_eq_aeval
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:08:59.974897+00:00
-- url     : https://prove2.me/theorems/c5afddcb-3657-4557-b1a6-13b14fa4128f
-- title:
--   Lv: alg Hom coe eq aeval
-- statement:
--   The Lv construction uses the alg Hom coe eq aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/ConstantCoeffAeval.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/ConstantCoeffAeval.lean#L9-L22

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_e2.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstantCoeffAeval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries IsLocalRing

theorem LevelStatements.Lv.algHom_coe_eq_aeval {O T : Type} [CommRing O] [CommRing T] [Algebra O T]
    (ρ : PowerSeries O →ₐ[O] T) (r : Polynomial O) :
    ρ (r : PowerSeries O) = Polynomial.aeval (ρ X) r := by sorry
