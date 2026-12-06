-- Prove2me | Theorems.hex_c8.hex_be.Thm_GlobalTheory_AdjBlock_comap_range_adjoint_le_blockSum
-- name    : GlobalTheory.AdjBlock.comap_range_adjoint_le_blockSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:53:44.108474+00:00
-- url     : https://prove2.me/theorems/c8bed04d-a33e-53e9-a889-8a088d213fa5
-- title:
--   Adj Block: comap range adjoint le block Sum
-- statement:
--   The Adj Block construction uses the comap range adjoint le block Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapRangeAdjointLeBlockSum.lean#L174-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComapRangeAdjointLeBlockSum.lean#L174-L235

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory GlobalTheory.AdjBlock
variable {K V H E Pl : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {σ : K →+* ℂ} {j : V →ₛₗ[σ] H} {ι : Type} [Fintype ι] {b : Module.Basis ι K V}

theorem GlobalTheory.AdjBlock.comap_range_adjoint_le_blockSum (hli : LinearIndependent ℂ fun i => j (b i))
    (hsp : Submodule.span ℂ (Set.range j) = ⊤) {op : Pl × ℕ → Module.End K V} (hc : Col.PairComm op)
    (hs : Col.SplitOver op) {n r t : ℕ} {q : Pl → ℕ} (hq : ∀ P, 0 < q P) {bl : List (Pl → K)}
    (hn : n = r + bl.length * t) (h0 : ∀ P, op (P, 0) = 1) (hz : ∀ P k, n < k → op (P, k) = 0)
    (Θ : H →ₗ[ℂ] E) {T : Pl × ℕ → Module.End ℂ E} (hT0 : ∀ P, T (P, 0) = 1) (hTc : Col.PairComm T)
    (hTn : ∀ i, Commute (T i) (LinearMap.adjoint (T i))) (s : Pl → ℂ)
    (hup : ∀ (c : Pl × ℕ → ℂ) (e : E), (∀ i, T i e = c i • e) → ∀ P k, 1 ≤ k → k ≤ n → ∀ U : Module.End ℂ H,
      (∀ v, U (j v) = j (op (P, k) v)) → U (LinearMap.adjoint Θ e) =
        eigOf (q P) ((Col.heckePoly r q c P).comp (C (s P) * X) *
          ((bl.map fun ν => Col.blockPoly (ν P) (q P) t).prod).map σ) k • LinearMap.adjoint Θ e) :
    (LinearMap.range (LinearMap.adjoint Θ)).comap j ≤ Col.blockSum n q t bl op := by sorry
