-- Prove2me | Theorems.hex_7b.hex_44.Thm_GlobalTheory_PMon_Extract_abstract
-- name    : GlobalTheory.PMon.Extract.abstract
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:41:42.732904+00:00
-- url     : https://prove2.me/theorems/7b44a4cb-26be-5ba4-bc7c-17602bed2f63
-- title:
--   Extract: abstract
-- statement:
--   The Extract construction uses the abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusFixedMatrixUnitsOfLatticeBasis.lean#L110-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusFixedMatrixUnitsOfLatticeBasis.lean#L110-L267

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_ea.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusFixedMatrixUnitsOfLatticeBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Extract

theorem GlobalTheory.PMon.Extract.abstract {F B R n : Type} [Field F] [CommRing B] [Algebra F B] [CommRing R] [Fintype n] [DecidableEq n]
    {r : ℕ} (hr : 0 < r) (φ : B →ₐ[F] B) (ι : B →+* R) (S : Subring R) (hS : ∀ q : F, ι (algebraMap F B q) ∈ S)
    (w : Fin r → B) (hw : ∀ k, (φ ^ r) (w k) = w k) (hwu : ∀ k, IsUnit (w k))
    (p q : Matrix (n × Fin r) (n × Fin r) B) (hp : ∀ a b, p a b = if a.1 = b.1 then (φ ^ (a.2 : ℕ)) (w b.2) else 0)
    (hpq : p * q = 1) (hpS : ∀ a b, ι (p a b) ∈ S) (hqS : ∀ a b, ι (q a b) ∈ S)
    (U : Fin r → GL n R) (d : n × Fin r → R) (hd : ∀ x, IsUnit (d x))
    (A₀ : GL (n × Fin r) B)
    (hA₀ : ∀ i j, φ ((A₀ : Matrix (n × Fin r) (n × Fin r) B) i j) = (A₀ : Matrix (n × Fin r) (n × Fin r) B) i j)
    (W₀ : GL (n × Fin r) R) (hW₀ : ∀ i j, (W₀ : Matrix (n × Fin r) (n × Fin r) R) i j ∈ S)
    (hW₀' : ∀ i j, ((W₀⁻¹ : GL (n × Fin r) R) : Matrix (n × Fin r) (n × Fin r) R) i j ∈ S)
    (hA : (A₀ : Matrix (n × Fin r) (n × Fin r) B).map ι =
      q.map ι * Matrix.blockDiagonal (fun m => (U m : Matrix n n R)) * Matrix.diagonal d *
        (W₀ : Matrix (n × Fin r) (n × Fin r) R))
    (a : n → n → B)
    (hsp : Submodule.span F (Set.range fun (jk : n × Fin r) (i : n) => w jk.2 * a jk.1 i) =
      Submodule.span F (Set.range fun (c : n × Fin r) (i : n) =>
        ∑ k, w k * (A₀ : Matrix (n × Fin r) (n × Fin r) B) (i, k) c)) :
    ∃ A : GL n B, (∀ i j, (φ ^ r) ((A : Matrix n n B) i j) = (A : Matrix n n B) i j) ∧
      ∀ m : Fin r, ∃ V : GL n R, (∀ i j, (V : Matrix n n R) i j ∈ S) ∧
        (∀ i j, ((V⁻¹ : GL n R) : Matrix n n R) i j ∈ S) ∧
        (A : Matrix n n B).map (fun b => ι ((φ ^ (m : ℕ)) b)) =
          (U m : Matrix n n R) * Matrix.diagonal (fun j => d (j, m)) * (V : Matrix n n R) := by sorry
