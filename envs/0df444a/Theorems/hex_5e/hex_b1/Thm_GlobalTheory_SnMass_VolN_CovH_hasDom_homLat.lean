-- Prove2me | Theorems.hex_5e.hex_b1.Thm_GlobalTheory_SnMass_VolN_CovH_hasDom_homLat
-- name    : GlobalTheory.SnMass.VolN.CovH.hasDom_homLat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:05:00.258378+00:00
-- url     : https://prove2.me/theorems/5eb1b63c-1ba9-5ee4-97f8-0eb9eed1e4ae
-- title:
--   Cov H: has Dom hom Lat
-- statement:
--   The Cov H construction uses the has Dom hom Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L605-L777
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L605-L777

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_4c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.CovH
open GlobalTheory.HomCovolume GlobalTheory.SnMass.FrameDual GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
variable {E : Type} [Field E] [NumberField E]
attribute [local instance] haar_two

theorem GlobalTheory.SnMass.VolN.CovH.hasDom_homLat (hE : IsTotallyComplex E) (σ : E →+* E) (hσ : ∀ x, σ (σ x) = x)
    (hτ : ∀ (τ : E →+* ℂ) (x : E), τ (σ x) = star (τ x)) {k r : ℕ}
    {J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E} (hJ : ∀ i j, σ (J j i) = J i j) (hdetJ : J.det ≠ 0)
    {Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E)} (hSD : GlobalTheory.SgGlob.SelfDual σ J Λ)
    {P : Matrix (Fin (2 * r + k + 1)) (Fin (r + 1)) E} {f : Matrix (Fin (2 * r + k + 1)) (Fin r) E} {T : E}
    (hPP : pairM σ J P P = TF r T) (hDu : IsDual σ J P f) (hLat : tupLat (id1 E r) (sideM P f) ≤ Λ)
    {A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hMod : ∀ w, (A w)ᴴ * Hpk k r * A w = J.map w.embedding) {s : Fin r → ℝ} (hs : ∀ a, 0 < s a)
    (hAd : Adapted A P f s) {I : FractionalIdeal (𝓞 E)⁰ E} (hI : I ≠ 0) (hIs : Stab σ I) {c : ℝ} (hc : 0 < c) :
    HasDom volume (homLat σ J Λ P f A I c)
      (ENNReal.ofReal (((FractionalIdeal.absNorm I : ℝ) * Formalism.HermitianLatticesTheory.vInv E ^ Formalism.HermitianLatticesTheory.fDeg E *
        c ^ (2 * Fintype.card (InfinitePlace E))) ^ (k + 1))) := by sorry
