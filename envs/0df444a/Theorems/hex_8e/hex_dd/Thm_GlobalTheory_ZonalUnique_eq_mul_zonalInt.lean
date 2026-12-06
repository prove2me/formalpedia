-- Prove2me | Theorems.hex_8e.hex_dd.Thm_GlobalTheory_ZonalUnique_eq_mul_zonalInt
-- name    : GlobalTheory.ZonalUnique.eq_mul_zonalInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:36.068976+00:00
-- url     : https://prove2.me/theorems/8edd8f64-fe00-5f01-927a-3af0c0a0807e
-- title:
--   Zonal Unique: eq mul zonal Int
-- statement:
--   The Zonal Unique construction uses the eq mul zonal Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BiInvariantEigenfunctionEqMulZonalSpherical.lean#L33-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BiInvariantEigenfunctionEqMulZonalSpherical.lean#L33-L62

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f2.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsParahoricAndIntegralGLDoubleCosetRepsStatement
import Definitions.hex_55.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SatakeTrivialRangeBound
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBorelSphericalFunctionStatement
import Definitions.hex_6e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumBorelSphericalDoubleCosetRepsMulStatement
import Definitions.hex_b1.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumBorelSphericalOverDiagonalDoubleCosetRepsStatement
import Definitions.hex_7c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeSubsetSumStatement
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZonalIntBiInvariantStatement
import Definitions.hex_f9.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZonalIntOneEqOneStatement
import Definitions.hex_24.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZonalIntEigStatement
import Definitions.hex_f2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitoneStatement
import Definitions.hex_16.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanDecompositionDominanceLocalFieldStatement
import Definitions.hex_29.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanDecompositionDominanceOrderStatement
import Definitions.hex_83.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiInvariantEigenfunctionEqMulZonalSpherical
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.ZonalUnique

theorem GlobalTheory.ZonalUnique.eq_mul_zonalInt : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N : ℕ) [MeasurableSpace (GL (Fin N) k)] [BorelSpace (GL (Fin N) k)] (μK : Measure (GL (Fin N) k)) [μK.IsHaarMeasure], μK (KO k (Fin N)) = 1 → ∀ (ϖ : kˣ), valuation k (ϖ : k) = uniformizer k → ∀ α : Fin N → ℂˣ, ∃ ψ : GL (Fin N) k → ℂ, IsBorelSph k (borelParam (resCard k) α) ψ ∧ ∀ f : GL (Fin N) k → ℂ, (∀ κ ∈ KO k (Fin N), ∀ m, f (κ * m) = f m ∧ f (m * κ) = f m) → (∀ (s : Finset (Fin N)) R, IsRepsK (torusElt k (Fin N) ϖ (indic s)) R → ∀ m, ∑ g ∈ R, f (m * g) = genVal (resCard k) 0 N (Finset.univ.val.map α) s.card * f m) → ∀ m, f m = f 1 * zonalInt μK ψ m := by sorry
