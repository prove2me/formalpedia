-- Prove2me | Theorems.hex_a0.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_SncPull_adjoin_insert_eq
-- name    : GlobalTheory.CompanionTheory.Ar.SncPull.adjoin_insert_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:04:48.182171+00:00
-- url     : https://prove2.me/theorems/a0c9e03e-bfa0-5ebb-a4dc-679a46cb5a41
-- title:
--   Snc Pull: adjoin insert eq
-- statement:
--   The Snc Pull construction uses the adjoin insert eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncModelAddedCoords.lean#L21-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncModelAddedCoords.lean#L21-L39

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_02.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AddJFintype
import Definitions.hex_b2.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelReindexedCoords
import Definitions.hex_38.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominantSmoothMapCoordsStatement
import Definitions.hex_64.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FractionFieldCoordsGeneratedStatement
import Definitions.hex_f1.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothMapLocalizationCompatStatement
import Definitions.hex_bc.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerRankTranscendenceDegreeStatement
import Definitions.hex_34.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerRankLocalizationBoundStatement
import Definitions.hex_08.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelAddedCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagStep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncPull
open GlobalTheory.CompanionTheory.Ar.SncRefine

theorem GlobalTheory.CompanionTheory.Ar.SncPull.adjoin_insert_eq {K : Type} [Fintype K] {J : K → Type} {Ω : Type} [Field Ω] [CharZero Ω]
    (y : (Σ k, J k) → Ω) (c : (k : K) → J k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (t : Ω) :
    Algebra.adjoin ℚ (insert t ((Algebra.adjoin ℤ (Set.range fun d => seg y d / seg y c) : Subalgebra ℤ Ω) : Set Ω)) =
      Algebra.adjoin ℚ (insert t (Set.range (bratio y c))) := by sorry
