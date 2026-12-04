-- Prove2me | Theorems.hex_ae.hex_22.Thm_GlobalTheory_CompanionTheory_ThetaCoord_Cont_exists_clopen_superset
-- name    : GlobalTheory.CompanionTheory.ThetaCoord.Cont.exists_clopen_superset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:17:14.544518+00:00
-- url     : https://prove2.me/theorems/ae22c4f1-7bfb-550e-bd6a-d68c5621e7c3
-- title:
--   Cont: exists clopen superset
-- statement:
--   The Cont construction uses the exists clopen superset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IndicatorMemSBOfIsClopen.lean#L65-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IndicatorMemSBOfIsClopen.lean#L65-L80

import Mathlib
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDom
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_67.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorMemSBOfIsClopen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.WeilM Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory GlobalTheory.CompanionTheory.ThetaCoord
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaCoord GlobalTheory.CompanionTheory.ThetaCoord.Cont
variable {F : Type} [Field F] [NumberField F] {κ : Type}
open GroundTheory.Global

theorem GlobalTheory.CompanionTheory.ThetaCoord.Cont.exists_clopen_superset [Fintype κ] {S : Set (κ → FiniteAdeleRing (𝓞 F) F)} (hS : IsCompact S) :
    ∃ V, IsClopen V ∧ IsCompact V ∧ S ⊆ V := by sorry
