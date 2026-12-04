-- Prove2me | Theorems.hex_5d.hex_3c.Thm_GlobalTheory_LiftCong_finHom_map_eq
-- name    : GlobalTheory.LiftCong.finHom_map_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:31:33.911485+00:00
-- url     : https://prove2.me/theorems/5d3cfdf4-9285-57e8-80b3-6df410151d1e
-- title:
--   Lift Cong: fin Hom map eq
-- statement:
--   The Lift Cong construction uses the fin Hom map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelLiftFiniteCongruence.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelLiftFiniteCongruence.lean#L87-L92

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_71.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelLiftFiniteCongruence
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftCong
set_option maxHeartbeats 1600000

theorem GlobalTheory.LiftCong.finHom_map_eq {D : D7} (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (κ : GA D V)
    (h : finR V rfl κ ∈ Formalism.L2.DIV.St β) :
    (finHom V κ).1.map (swapAE D) =
      β.val * (Formalism.L2.DIV.pullFr β ⟨finR V rfl κ, h⟩).val.map (OAf D).subtype * (β⁻¹ : GL (Fin V.rank) (EAf D)).val := by sorry
