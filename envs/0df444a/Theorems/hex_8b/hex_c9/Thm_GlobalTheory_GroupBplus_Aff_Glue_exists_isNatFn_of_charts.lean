-- Prove2me | Theorems.hex_8b.hex_c9.Thm_GlobalTheory_GroupBplus_Aff_Glue_exists_isNatFn_of_charts
-- name    : GlobalTheory.GroupBplus.Aff.Glue.exists_isNatFn_of_charts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:56:37.206226+00:00
-- url     : https://prove2.me/theorems/8bc932b1-eac7-5e52-bce6-c702678d161b
-- title:
--   Glue: exists is Nat Fn of charts
-- statement:
--   The Glue construction uses the exists is Nat Fn of charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFunctionsGlue.lean#L76-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFunctionsGlue.lean#L76-L175

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_05.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFreeAffineOpenStatement
import Definitions.hex_f6.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfLocalCoveringStatement
import Definitions.hex_50.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingFromLocalizationsAwayStatement
import Definitions.hex_d4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledMaximalCompactProductStatement
import Definitions.hex_68.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgHomLocalizationAwayVanishStatement
import Definitions.hex_c0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFunctionsGlue
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.Glue

theorem GlobalTheory.GroupBplus.Aff.Glue.exists_isNatFn_of_charts : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → ∀ (Idx : Type) (q : Idx → PrimeSpectrum R) (c : ∀ i, PreChart G N (q i)), (∀ (k : Type) [Field k] [Algebra R k] (z : Tors G N k), ∃ i, Set.range z.1.left ⊆ (c i).W) → ∀ g : Tors G N K → K, (∀ i, ∃ a : (c i).C, ∀ ψ : (c i).C →ₐ[R] K, ψ a = g (torsMap ψ (c i).j)) → ∃ σ, IsNatFn G N σ ∧ ∀ x, σ K x = g x := by sorry
