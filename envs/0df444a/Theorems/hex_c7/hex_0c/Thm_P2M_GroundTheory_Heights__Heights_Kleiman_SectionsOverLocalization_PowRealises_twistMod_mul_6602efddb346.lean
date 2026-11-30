-- Prove2me | Theorems.hex_c7.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_twistMod_mul_6602efddb346
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_twistMod_mul_6602efddb346
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:01:15.247459+00:00
-- url     : https://prove2.me/theorems/c70cf8e4-8048-587f-a3ee-89d0681bdf99
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises twist Mod mul 6602efddb346: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises twis
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises twist Mod mul 6602efddb346 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pow Realises twist Mod mul 6602efddb346 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistModNatMul.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistModNatMul.lean#L32-L37

import Mathlib
import Definitions.hex_b8.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTer
import Definitions.hex_1b.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherRest
import Definitions.hex_7d.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTail
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_db.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistModNatMul
import Theorems.hex_32.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_Away_twistMod_mul_67d3a62e5b05

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_twistMod_mul_6602efddb346 (a b : ℤ) (I : Kleiman.Chart x) :
    Kleiman.twistMod F x a I * Kleiman.twistMod F x b I = Kleiman.twistMod F x (a + b) I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«PowRealises».«twistMod_mul» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_twistMod_mul_6602efddb346
