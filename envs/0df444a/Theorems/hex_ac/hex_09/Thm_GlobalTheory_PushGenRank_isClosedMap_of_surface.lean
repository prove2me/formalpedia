-- Prove2me | Theorems.hex_ac.hex_09.Thm_GlobalTheory_PushGenRank_isClosedMap_of_surface
-- name    : GlobalTheory.PushGenRank.isClosedMap_of_surface
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:32.123082+00:00
-- url     : https://prove2.me/theorems/ac090ce2-5a85-5db4-8166-11912f91b51c
-- title:
--   Push Gen Rank: is Closed Map of surface
-- statement:
--   The Push Gen Rank construction uses the is Closed Map of surface property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenRankPushforwardAmpleTwist.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenRankPushforwardAmpleTwist.lean#L25-L36

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
import Definitions.hex_2f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPreimageGenericStatement
import Definitions.hex_07.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRankPushforwardStatement
import Definitions.hex_f0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenRankPushforwardAmpleTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PushGenRank

theorem GlobalTheory.PushGenRank.isClosedMap_of_surface (k : Type) [Field k] (T T' : Scheme.{0}) [Algebra k Γ(T, ⊤)]
    [Algebra k Γ(T', ⊤)] [IsIntegral T] [IsIntegral T'] (hT : IsProjSurface k T)
    (hT' : IsProjSurface k T') (ρ : T' ⟶ T) (hρ : ρ ≫ strHom k T = strHom k T') :
    IsClosedMap ρ.base := by sorry
