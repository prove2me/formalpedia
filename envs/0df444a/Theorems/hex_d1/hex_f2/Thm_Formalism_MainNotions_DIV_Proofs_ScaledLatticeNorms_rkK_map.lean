-- Prove2me | Theorems.hex_d1.hex_f2.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_rkK_map
-- name    : Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.rkK_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:37:40.831544+00:00
-- url     : https://prove2.me/theorems/d1f2c4eb-db5f-55a2-b54c-f4083bb3e9cb
-- title:
--   Scaled Lattice Norms: rk K map
-- statement:
--   The Scaled Lattice Norms construction uses the rk K map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L70-L74

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
  {V ι : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Fintype ι] [DecidableEq ι]
  {W κ : Type} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [Fintype κ] [DecidableEq κ]

theorem Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.rkK_map (ψ : V →ₗ[K] W) (hψ : Function.Injective ψ) (M : Submodule (𝓞 K) V) :
    Formalism.HN.rkK (M.map (ψ.restrictScalars (𝓞 K))) = Formalism.HN.rkK M := by sorry
