-- Prove2me | Theorems.hex_af.hex_4f.Thm_GlobalTheory_T_reduction_regular_functions_good_primes
-- name    : GlobalTheory.T.reduction_regular_functions_good_primes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:34:06.362125+00:00
-- url     : https://prove2.me/theorems/af4f06be-c287-5101-9943-c15d4af9e164
-- title:
--   T: reduction regular functions good primes
-- statement:
--   The T construction uses the reduction regular functions good primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionRegularFunctionsGoodPrimesStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionRegularFunctionsGoodPrimesStatement.lean#L11-L12

import Mathlib
import Definitions.hex_39.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionRegularFunctionsGoodPrimes
import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_00.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicPointSpecializing
import Definitions.hex_53.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtPointsOverPrimeBound
import Definitions.hex_8c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionRegularFunctionsGoodPrimesStatement
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.WholeFlag GlobalTheory.ShFam.Pad
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reduction_regular_functions_good_primes : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (p : ℕ), p.Prime → ∀ (W : Y.X.Opens), genericPoint Y.X ∈ W → ∀ (U : V.X.Opens) {S : Type} (f : S → V.X.functionField), (∀ s (z : V.G), V.j z ∈ U → RegAt (V.j z) (f s)) → (∀ v : HeightOneSpectrum (𝓞 F), resP v = p → ∀ (e : TrueGeo.Ext v) (y : AlgPt Y), below y.1 ∈ W → ∀ (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X), z ≫ V.π = y.1 → spMap e.O.subtype ≫ yt = z ≫ V.j → ⊤ ≤ yt ⁻¹ᵁ U → (∀ s, e.w (valAt (z ≫ V.j) (f s)) ≤ 1) ∧ ∃ s, e.w (valAt (z ≫ V.j) (f s)) = 1) → ∀ x ∈ U, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ s, UnitAt x (f s) := by sorry
