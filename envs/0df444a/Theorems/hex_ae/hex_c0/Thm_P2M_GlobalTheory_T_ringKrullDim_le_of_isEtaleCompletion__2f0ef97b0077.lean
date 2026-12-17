-- Prove2me | Theorems.hex_ae.hex_c0.Thm_P2M_GlobalTheory_T_ringKrullDim_le_of_isEtaleCompletion__2f0ef97b0077
-- name    : P2M_GlobalTheory_T_ringKrullDim_le_of_isEtaleCompletion__2f0ef97b0077
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:47:46.251476+00:00
-- url     : https://prove2.me/theorems/aec02cb5-09b5-54b4-9637-df5289217b92
-- title:
--   P2 M Global Theory T ring Krull Dim le of is Etale Completion  2f0ef97b0077: P2 M Global Theory T ring Krull Dim le of is Etale Completion  2f0ef97b0077
-- statement:
--   The P2 M Global Theory T ring Krull Dim le of is Etale Completion  2f0ef97b0077 construction uses the P2 M Global Theory T ring Krull Dim le of is Etale Completion  2f0ef97b0077 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingKrullDimLeOfIsEtaleCompletionStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingKrullDimLeOfIsEtaleCompletionStatement.lean#L16-L17

import Mathlib
import Definitions.hex_5c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimLeOfIsEtaleCompletion
import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Definitions.hex_1c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimLeOfIsEtaleCompletionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.Poinc GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_ringKrullDim_le_of_isEtaleCompletion__2f0ef97b0077 : ∀ (O A : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (ψ : O →+* A) [IsLocalHom ψ], IsEtaleCompletion ψ → ringKrullDim A ≤ ringKrullDim O := by sorry

alias «GlobalTheory».«T».«ringKrullDim_le_of_isEtaleCompletion'» := P2M_GlobalTheory_T_ringKrullDim_le_of_isEtaleCompletion__2f0ef97b0077
