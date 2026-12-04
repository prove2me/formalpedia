-- Prove2me | Theorems.hex_4d.hex_09.Thm_GlobalTheory_PMon_ResIndep_key
-- name    : GlobalTheory.PMon.ResIndep.key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:24:36.547495+00:00
-- url     : https://prove2.me/theorems/4d09d65b-4269-5825-bf00-16611ca6122f
-- title:
--   Res Indep: key
-- statement:
--   The Res Indep construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidueIndepOfNotReducibleOverUnramified.lean#L52-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidueIndepOfNotReducibleOverUnramified.lean#L52-L87

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_3a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReducibleOfStableRationalRowSubspaceStatement
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueIndepOfNotReducibleOverUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.ResIndep
variable {l : ℕ} [Fact l.Prime]
variable (P : LocPrime l) {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.PMon.ResIndep.key {K : FinExt l} {r : ℕ} {ρ : ↥(GK K) →* GL n ↥(MaximalUnramifiedExtension l)} (hR : IsRat r ρ) (m : ℕ) (u : n → P.R.BdR) (a : ℤ)
    (g : ↥(GK K))
    (hrel : (matD P ρ m g).mulVec (fun i => P.actQdR (g : GQ l) (u i)) =
      algebraMap ℚ_[l] P.R.BdR ((P.χQ (g : GQ l) ^ a : ℚ_[l]ˣ) : ℚ_[l]) • u)
    (d : n → ↥(MaximalUnramifiedExtension l)) (hd : ∀ i, fr l r (d i) = d i)
    (h : resS P m u (Matrix.vecMul d (ρ g : Matrix n n ↥(MaximalUnramifiedExtension l))) ∈ Fil P 1) : resS P m u d ∈ Fil P 1 := by sorry
