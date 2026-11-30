-- Prove2me | Theorems.hex_57.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isSubvar_iff_relDim_38a0b778c9ef
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isSubvar_iff_relDim_38a0b778c9ef
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:49.846018+00:00
-- url     : https://prove2.me/theorems/57fe50be-a020-55cc-ba19-40a9a38dfba3
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Subvar iff rel Dim 38a0b778c9ef: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Subvar iff rel Dim
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Subvar iff rel Dim 38a0b778c9ef construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Subvar iff rel Dim 38a0b778c9ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqAlt.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqAlt.lean#L135-L138

import Mathlib
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_2d.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PHilbertPositive
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_87.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PCutRegular
import Definitions.hex_de.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqAlt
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver secOver secMOver)
noncomputable section
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isSubvar_iff_relDim_38a0b778c9ef (x : Fin (N + 1) → Ω) (e : ℕ) :
    Kleiman.IsSubvar x (Kleiman.primeOf (S := F) x) e ↔
      (∃ i, x i ≠ 0) ∧ FieldNumbers.relDim (mIdealOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x)) = ((e : ℕ) : WithBot (WithTop ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isSubvar_iff_relDim» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isSubvar_iff_relDim_38a0b778c9ef
