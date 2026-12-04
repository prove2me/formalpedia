-- Prove2me | Theorems.hex_61.hex_be.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_scale_map
-- name    : Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.scale_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:37:42.362341+00:00
-- url     : https://prove2.me/theorems/61be9068-0205-545c-8e3c-448ae51c44e5
-- title:
--   Scaled Lattice Norms: scale map
-- statement:
--   The Scaled Lattice Norms construction uses the scale map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L92-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L92-L127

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

theorem Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.scale_map (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (hX : ∀ v, IsUnit (X v).det)
    (b' : Basis κ K W) (X' : InfinitePlace K → Matrix κ κ ℂ) (hX' : ∀ v, IsUnit (X' v).det)
    (ψ : V →ₗ[K] W) (hψ : Function.Injective ψ) (c : ℝ) (hc : 0 < c)
    (hn : ∀ v x, Formalism.HermitianLatticesTheory.normAt b' X' v (ψ x) ^ 2 = c * Formalism.HermitianLatticesTheory.normAt b X v x ^ 2)
    (M : Submodule (𝓞 K) V) (hM : M.FG) (hM0 : M ≠ ⊥) :
    Formalism.HN.muDef b' X' (M.map (ψ.restrictScalars (𝓞 K))) = Formalism.HN.muDef b X M - Real.log c ∧
    Formalism.HN.muMaxDef b' X' (M.map (ψ.restrictScalars (𝓞 K))) = Formalism.HN.muMaxDef b X M - Real.log c := by sorry
