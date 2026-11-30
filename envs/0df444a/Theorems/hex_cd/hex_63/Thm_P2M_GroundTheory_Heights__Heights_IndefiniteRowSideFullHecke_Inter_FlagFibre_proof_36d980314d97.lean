-- Prove2me | Theorems.hex_cd.hex_63.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_FlagFibre_proof_36d980314d97
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_FlagFibre_proof_36d980314d97
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T13:30:40.290204+00:00
-- url     : https://prove2.me/theorems/cd63a1bc-d92a-43f7-abd0-e171e2a36fac
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Flag Fibre proof 36d980314d97: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Flag Fibre proof 36d980
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Flag Fibre proof 36d980314d97 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Inter Flag Fibre proof 36d980314d97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFlagFibre.lean#L213-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFlagFibre.lean#L213-L244

import Mathlib
import Definitions.hex_0d.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FlagBundleSt
import Definitions.hex_eb.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LinEmbedSt
import Definitions.hex_27.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FlagDimSt
import Definitions.hex_f8.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_RelBaseChangeSt
import Definitions.hex_8b.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCauchyBinet
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_65.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFlagFibre
import Theorems.hex_33.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_CauchyBinet_proof_066722d63378

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_FlagFibre_proof_36d980314d97
    (hEU : ∀ (K : Type) [Fintype K] (F : Type) [Field F] (ι : K → Type) [∀ k, Fintype (ι k)],
      ExistsUniqueStatement F ι)
    (hBC : ∀ (K : Type) [Fintype K] (F F' : Type) [Field F] [Field F'] [Algebra F F'] (ι : K → Type)
      [∀ k, Fintype (ι k)], BaseChangeStatement F F' ι)
    (hLin : LinEmbed.Statement) (hDim : FlagDim.Statement) (hRel : RelBaseChange.Statement) :
    FlagFibre.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Inter».«FlagFibre».«proof» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_FlagFibre_proof_36d980314d97
