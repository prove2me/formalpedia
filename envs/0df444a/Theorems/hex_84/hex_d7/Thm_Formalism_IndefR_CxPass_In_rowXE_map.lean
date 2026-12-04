-- Prove2me | Theorems.hex_84.hex_d7.Thm_Formalism_IndefR_CxPass_In_rowXE_map
-- name    : Formalism.IndefR.CxPass.In.rowXE_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:32:41.521476+00:00
-- url     : https://prove2.me/theorems/84d71090-7f4c-5e51-9a8c-01ef9a21ae96
-- title:
--   In: row XE map
-- statement:
--   The In construction uses the row XE map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L818-L833
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L818-L833

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)

theorem Formalism.IndefR.CxPass.In.rowXE_map {Bs : DefBase K} (D1 D2 : DefSide Bs) (h1 : D1.WF) (h2 : D2.WF)
    (Y1 : Matrix (Fin (D1.dQ Bs.μ0)) (Fin (D1.dQ Bs.μ0)) ℂ) (hY1 : IsUnit Y1.det)
    (Y2 : Matrix (Fin (D2.dQ Bs.μ0)) (Fin (D2.dQ Bs.μ0)) ℂ) (hY2 : IsUnit Y2.det)
    (κ : InfinitePlace K → ℝ) (hκ : ∀ v, 0 < κ v) (lam : Bs.J → Bs.Ix → InfinitePlace K → ℝ)
    (hlam : ∀ j p v, 0 < lam j p v) (M : Matrix (Fin (D2.dQ Bs.μ0)) (Fin (D1.dQ Bs.μ0)) K)
    (hM : ∀ p x, x ∈ D1.Qp Bs.μ0 p → M *ᵥ x ∈ D2.Qp Bs.μ0 p) (c : ℂ) (v : InfinitePlace K) (hv : v ≠ Bs.v0)
    (hq : ∀ x y, Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (D1.XQ Bs.μ0) v x y =
      c * Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (D2.XQ Bs.μ0) v (M *ᵥ x) (M *ᵥ y))
    (x y : Fin (D1.dQ Bs.μ0) → K) :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (rowXE D1 Y1 κ lam) v x y =
      c * Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (rowXE D2 Y2 κ lam) v (M *ᵥ x) (M *ᵥ y) := by sorry
