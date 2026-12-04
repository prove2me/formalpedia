-- Prove2me | Theorems.hex_a3.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_transfer_gen
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.transfer_gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:59:30.123713+00:00
-- url     : https://prove2.me/theorems/a3f3eac5-5b14-5c3e-a389-181d32f09231
-- title:
--   Div Passage2: transfer gen
-- statement:
--   The Div Passage2 construction uses the transfer gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L490-L659
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L490-L659

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.transfer_gen [IsTotallyComplex K] (u u' : ∀ s : A.S, Fin (A.nS s) → Matrix (Fin A.Dg) (Fin A.Dg) K)
    (hF : A.FramesG) (hL : A.LatG) (hRows : A.RowsG) (hGp : 0 < A.G)
    (i0 : A.ep0 * A.ep0 = A.ep0) (i1 : A.ep1 * A.ep1 = A.ep1)
    (c0 : ∀ s, A.es s * A.ep0 = A.ep0 * A.es s) (c1 : ∀ s, A.es s * A.ep1 = A.ep1 * A.es s)
    (n0 : ∀ x ∈ A.Rg, ((A.G : ℕ) : 𝓞 K) • (A.ep0 *ᵥ x) ∈ A.Rg)
    (n1 : ∀ x ∈ A.Rg, ((A.G : ℕ) : 𝓞 K) • (A.ep1 *ᵥ x) ∈ A.Rg)
    (a0 : ∀ v (x y : Fin A.Dg → K), majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v (A.ep0 *ᵥ x) y =
      majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v x (A.ep0 *ᵥ y))
    (a1 : ∀ v (x y : Fin A.Dg → K), majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v (A.ep1 *ᵥ x) y =
      majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v x (A.ep1 *ᵥ y))
    (hO1 : ∀ s, A.es s * A.es s = A.es s) (hO2 : ∀ s t, s ≠ t → A.es s * A.es t = 0)
    (hE : ∑ s, A.es s = 1) (hI : ∀ s, ∀ x ∈ A.Rg, ((A.G : ℕ) : 𝓞 K) • (A.es s *ᵥ x) ∈ A.Rg)
    (hA : ∀ s v (x y : Fin A.Dg → K), majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v (A.es s *ᵥ x) y =
      majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v x (A.es s *ᵥ y))
    (hu : ∀ s i, ∀ x ∈ A.Rg, u s i *ᵥ x ∈ A.Rg) (hu' : ∀ s i, ∀ x ∈ A.Rg, u' s i *ᵥ x ∈ A.Rg)
    (huc : ∀ s i v, Contr (tmat A.Xg v (u s i))) (hu'c : ∀ s i v, Contr (tmat A.Xg v (u' s i)))
    (hadj : ∀ s i v (x y : Fin A.Dg → K), majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v (u s i *ᵥ x) y =
      majAt (Pi.basisFun K (Fin A.Dg)) A.Xg v x (u' s i *ᵥ y))
    (hcu' : ∀ s i, A.es s * u' s i = u' s i * A.es s)
    (hDM : ∀ s, finrank K (LinearMap.range (A.ep1 * A.es s).mulVecLin) =
      A.nS s * finrank K (LinearMap.range (A.ep0 * A.es s).mulVecLin))
    (hXI : ∀ s (a : Fin (A.nS s) → Fin A.Dg → K), (∀ i, a i ∈ LinearMap.range (A.ep0 * A.es s).mulVecLin) →
      ∑ i, (A.ep1 * A.es s * u s i * A.ep0) *ᵥ a i = 0 → a = 0)
    (hNS : ∀ s, A.nS s ^ 2 ≤ A.G) :
    A.Ranks ∧ A.Deg0 ∧ A.Deg1 ∧ A.MaxT := by sorry
