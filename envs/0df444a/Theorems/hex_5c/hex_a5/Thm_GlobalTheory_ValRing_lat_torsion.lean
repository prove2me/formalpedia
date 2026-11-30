-- Prove2me | Theorems.hex_5c.hex_a5.Thm_GlobalTheory_ValRing_lat_torsion
-- name    : GlobalTheory.ValRing.lat_torsion
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:18:34.913146+00:00
-- url     : https://prove2.me/theorems/5ca533f4-92b0-58da-ad7c-cb79e880e62a
-- title:
--   Val Ring: lat torsion
-- statement:
--   The Val Ring construction uses the lat torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationRingModel.lean#L84-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationRingModel.lean#L84-L90

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueField
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_d2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ValRing
variable {K : Type} [Field K] (O : ValuationSubring K) {Γ : Type} [Group Γ] {n : ℕ}

theorem GlobalTheory.ValRing.lat_torsion (ρ : Γ →* GL (Fin n) K) (S : Finset Γ) : Submodule.torsion O (lat O ρ S) = ⊥ := by sorry
