-- Prove2me | Theorems.hex_d5.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_GR_PolAF_mem_afLat_of_cong
-- name    : GlobalTheory.CompanionTheory.Ar.GR.PolAF.mem_afLat_of_cong
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:30:23.418875+00:00
-- url     : https://prove2.me/theorems/d5186897-7a1a-59be-b53c-e3b89d823a70
-- title:
--   Pol AF: mem af Lat of cong
-- statement:
--   The Pol AF construction uses the mem af Lat of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PolarisedAugmentationTheorem.lean#L32-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PolarisedAugmentationTheorem.lean#L32-L50

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d1.hex_e9.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedAFStatement
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_90.hex_25.Def_ReciprocityTheory_DualLattices_ProdDvdOfIso
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_d8.hex_1a.Def_ReciprocityTheory_DualLattices_MemAugIdeal
import Definitions.hex_9e.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AugmentationQuotientEquivLatticeStatement
import Definitions.hex_98.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AugmentationLengthColengthBoundStatement
import Definitions.hex_60.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SymplecticPeriodMatrixIntegralityStatement
import Definitions.hex_6e.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeLengthMonoStrictStatement
import Definitions.hex_89.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AugmentationLengthsExistStatement
import Definitions.hex_79.hex_36.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedAugmentationTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.PolAF
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]

theorem GlobalTheory.CompanionTheory.Ar.GR.PolAF.mem_afLat_of_cong {p : ℕ} [Fact p.Prime] {g : ℕ} [Algebra ℤ_[p] R]
    (M : Submodule R (Nb p g → C)) (l : Ix g → R) (f : Nb p g → C) (hf : f ∈ M)
    (h : ∀ t : TT p g, ∃ r : R, algebraMap R C (∑ i, l i * algebraMap ℤ_[p] R (t i)) -
      f (red p g t) = algebraMap R C (p * r)) : l ∈ afLat p M := by sorry
