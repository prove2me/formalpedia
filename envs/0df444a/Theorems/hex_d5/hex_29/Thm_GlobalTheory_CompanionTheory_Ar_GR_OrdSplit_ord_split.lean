-- Prove2me | Theorems.hex_d5.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_GR_OrdSplit_ord_split
-- name    : GlobalTheory.CompanionTheory.Ar.GR.OrdSplit.ord_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:50:51.690688+00:00
-- url     : https://prove2.me/theorems/d5291488-a7d5-5207-b763-fa7d716ff977
-- title:
--   Ord Split: ord split
-- statement:
--   The Ord Split construction uses the ord split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/OrderPSquaredExtremalColength.lean#L306-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/OrderPSquaredExtremalColength.lean#L306-L443

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_b0.hex_0c.Def_ReciprocityTheory_DualLattices_FourierMapSmulLambdaWeight
import Definitions.hex_3f.hex_a8.Def_ReciprocityTheory_DualLattices_VIntCastLtOneOfDvd
import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_96.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsAddCharactersStatement
import Definitions.hex_05.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TensorProductHopfOrdersStatement
import Definitions.hex_ce.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrderPSquaredExtremalColength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.OrdSplit

theorem GlobalTheory.CompanionTheory.Ar.GR.OrdSplit.ord_split : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N], (∀ x : N, p • x = 0) → Fintype.card N = p ^ 2 → ∀ AA : HopfOrder (C := C) R N, ∀ cN, HasColen R v AA.carrier cN → cN ^ 2 = v (p : C) ^ (p ^ 2) → (∃ t : N, ∃ g ∈ AA.carrier, v (g t - g 0) = 1) → ∃ e : ZMod p × ZMod p ≃+ N, AA.carrier.map (LinearMap.funLeft R C (e : ZMod p × ZMod p → N)) = tens (Submodule.span R (Set.range fun (ψ : AddChar (ZMod p) C) (x : (ZMod p)) => ψ x)) (intFun R (ZMod p)) := by sorry
