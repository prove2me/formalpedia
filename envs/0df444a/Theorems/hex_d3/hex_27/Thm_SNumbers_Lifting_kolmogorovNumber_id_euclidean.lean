-- Prove2me | Theorems.hex_d3.hex_27.Thm_SNumbers_Lifting_kolmogorovNumber_id_euclidean
-- name    : SNumbers.Lifting.kolmogorovNumber_id_euclidean
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T03:13:04.449065+00:00
-- url     : https://prove2.me/theorems/d327bcf7-3f08-405a-9f80-cca8e34663b0
-- title:
--   Lifting: kolmogorov Number id euclidean
-- statement:
--   (S5) Normalisation on `id_{ℓ₂^{n+1}}`.
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/KolmogorovLifting.lean#L535-L540
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/KolmogorovLifting.lean#L535-L540

module
public import Definitions.hex_73.hex_48.Def_SNumbers_Approximation
public import Definitions.hex_14.hex_0c.Def_SNumbers_Kolmogorov
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.RieszLemma
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Definitions.hex_cd.hex_e9.Def_SNumbers_KolmogorovLifting
public import Theorems.hex_a5.hex_d9.Thm_SNumbers_kolmogorovNumber_id_euclidean

set_option autoImplicit true
@[expose] public section
public section
universe u
open scoped Cardinal NNReal ENNReal
open ContinuousLinearMap
open SNumbers
open SNumbers.Lifting
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {X Y : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [CompleteSpace X]
variable {𝕜 : Type u} [DenselyNormedField 𝕜] [CompleteSpace 𝕜]

theorem SNumbers.Lifting.kolmogorovNumber_id_euclidean (n : ℕ) :
    kolmogorovNumber
      (ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin (n + 1)))) n = 1 := by sorry
