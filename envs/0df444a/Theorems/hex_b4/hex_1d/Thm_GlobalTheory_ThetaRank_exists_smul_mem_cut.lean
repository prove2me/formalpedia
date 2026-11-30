-- Prove2me | Theorems.hex_b4.hex_1d.Thm_GlobalTheory_ThetaRank_exists_smul_mem_cut
-- name    : GlobalTheory.ThetaRank.exists_smul_mem_cut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:32:20.031499+00:00
-- url     : https://prove2.me/theorems/b41d77c0-b157-5d32-9dbd-4bb39410fdf0
-- title:
--   Theta Rank: exists smul mem cut
-- statement:
--   The Theta Rank construction uses the exists smul mem cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L431-L449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexRationalTmulCoord.lean#L431-L449

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)

theorem GlobalTheory.ThetaRank.exists_smul_mem_cut (i : X.Tw) (j : ℕ) (b : Bool) (k : ℕ) (Q : Finset (PlE D.host))
    (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ) (C : ClassAt Y i j b k Q ψ) (Z : CxAt Y i j b k Q ψ)
    (h0 : C.ClassSum (Y.MtLat i j b k Q ψ) (Y.thP i j b k Q ψ)) (h1 : Z.OrthSum (allK Y i j b k))
    (h2 : Z.PosScalar (Y.thP i j b k Q ψ)) (h3 : Z.GoodProj (allK Y i j b k) (eK Y i j b k))
    (T : Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b)) (hT : C.thetaReps ≤ T) :
    ∀ x ∈ ((V0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k),
      ∃ c : X.Ok i k, c ≠ 0 ∧ c • x ∈ T.map (eK Y i j b k) := by sorry
