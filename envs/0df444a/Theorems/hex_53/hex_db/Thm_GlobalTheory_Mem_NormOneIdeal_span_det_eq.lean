-- Prove2me | Theorems.hex_53.hex_db.Thm_GlobalTheory_Mem_NormOneIdeal_span_det_eq
-- name    : GlobalTheory.Mem.NormOneIdeal.span_det_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:30:49.848161+00:00
-- url     : https://prove2.me/theorems/53db8cdd-854e-5483-99db-e22869f79903
-- title:
--   Norm One Ideal: span det eq
-- statement:
--   The Norm One Ideal construction uses the span det eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelDetAdelicOfPinned.lean#L145-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelDetAdelicOfPinned.lean#L145-L193

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_b0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubSelfDual
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_b1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanValuationLe
import Definitions.hex_e0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelDetAdelicOfPinned
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Chr.IdlFact GlobalTheory.Mem.Chr.DetOrd WithZero
open scoped nonZeroDivisors TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NormOneIdeal
variable {L : Type} [Field L] [NumberField L]
variable {N : ℕ}

theorem GlobalTheory.Mem.NormOneIdeal.span_det_eq {M M' : Submodule (𝓞 L) (Fin N → L)} (h : M.FG)
    (hs : Submodule.span L (M : Set (Fin N → L)) = ⊤) (h' : M'.FG)
    (hs' : Submodule.span L (M' : Set (Fin N → L)) = ⊤) :
    Submodule.span (𝓞 L) {x | ∃ A : Matrix (Fin N) (Fin N) L, (∀ v ∈ M, A.mulVec v ∈ M') ∧ x = A.det} =
      ((detFI M' h' * (detFI M h)⁻¹ : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) := by sorry
