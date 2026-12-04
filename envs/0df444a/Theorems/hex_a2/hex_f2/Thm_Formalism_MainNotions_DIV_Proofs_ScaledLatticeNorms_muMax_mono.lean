-- Prove2me | Theorems.hex_a2.hex_f2.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_muMax_mono
-- name    : Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.muMax_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:32:58.289151+00:00
-- url     : https://prove2.me/theorems/a2f29eb9-3447-5471-a0f7-35ef006086d2
-- title:
--   Scaled Lattice Norms: mu Max mono
-- statement:
--   The Scaled Lattice Norms construction uses the mu Max mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L136-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L136-L145

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Theorems.hex_cb.hex_8b.Thm_Formalism_F_muMax_mono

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

theorem Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.muMax_mono (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (hX : ∀ v, IsUnit (X v).det)
    {M N : Submodule (𝓞 K) V} (hMN : M ≤ N) (hM : M.FG) (hN : N.FG) (hM0 : M ≠ ⊥) :
    Formalism.HN.muMaxDef b X M ≤ Formalism.HN.muMaxDef b X N := by sorry
