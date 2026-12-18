-- Prove2me | Theorems.hex_79.hex_7e.Thm_GlobalTheory_BplusDescent_exists_finiteDimensional_isDescended
-- name    : GlobalTheory.BplusDescent.exists_finiteDimensional_isDescended
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:10:25.417542+00:00
-- url     : https://prove2.me/theorems/797e07f5-f1d6-5687-a8d5-fa1c6fd6b97b
-- title:
--   Bplus Descent: exists finite Dimensional is Descended
-- statement:
--   The Bplus Descent construction uses the exists finite Dimensional is Descended property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticesGlueToVectorBundle.lean#L21-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticesGlueToVectorBundle.lean#L21-L59

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
import Definitions.hex_94.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsTop
import Definitions.hex_fe.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsToSubfieldStatement
import Definitions.hex_d2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplittingOfLatticeStatement
import Definitions.hex_03.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSplittingRestrictsStatement
import Definitions.hex_fb.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicOpenSectionScaledStatement
import Definitions.hex_bf.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSplittingGluesOnCoverStatement
import Definitions.hex_70.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAffOpCoverBasicOpenRefineStatement
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticesGlueToVectorBundle
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent
open GlobalTheory GlobalTheory.BplusDescent

theorem GlobalTheory.BplusDescent.exists_finiteDimensional_isDescended : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] (B : GlobalTheory.Vert.Model O) (J : Type) [Finite J] (h : ℕ) (L : J → ∀ U : AffOp B.X, Submodule U.Bp (Fin h → U.Bp)) (T : Set (Σ U : AffOp B.X, U.Bp)), T.Finite → (∀ j U, Module.Finite U.Bp (L j U) ∧ Module.Projective U.Bp (L j U) ∧ ∀ x : Fin h → U.Bp, (p : U.Bp) • x ∈ L j U) → (∀ j (U U' : AffOp B.X) (hle : U'.1 ≤ U.1), L j U' = Submodule.span U'.Bp (piMap (AffOp.res hle) (Fin h) '' (L j U : Set (Fin h → U.Bp)))) → ∃ K' : IntermediateField B.X.functionField (Kbar B.X), FiniteDimensional B.X.functionField K' ∧ (∀ t ∈ T, (t.2 : Kbar B.X) ∈ K') ∧ ∀ j U, IsDescended K' U (L j U) := by sorry
