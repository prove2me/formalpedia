-- Prove2me | Theorems.hex_bc.hex_2e.Thm_GlobalTheory_SnMass_VolN_CovH_eq_zero_of_orth
-- name    : GlobalTheory.SnMass.VolN.CovH.eq_zero_of_orth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:04:13.511686+00:00
-- url     : https://prove2.me/theorems/bc2e21e6-6158-56d2-9982-d09f74e79f02
-- title:
--   Cov H: eq zero of orth
-- statement:
--   The Cov H construction uses the eq zero of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L86-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeMiddleLatticeHomLatticeIdeal.lean#L86-L106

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
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.SnMass.VolN.CovH.eq_zero_of_orth (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (J j i) = J i j) (hdet : J.det ≠ 0) {r : ℕ}
    (e g : Fin r → Fin n → E)
    (hee : ∀ c d, form σ J (e c) (e d) = 0) (hgg : ∀ c d, form σ J (g c) (g d) = 0)
    (hge : ∀ c d, form σ J (g c) (e d) = if c = d then 1 else 0)
    (heg : ∀ c d, form σ J (e c) (g d) = if c = d then 1 else 0)
    {t : Fin n → E} (ht : ∀ b, form σ J t (e b) = 0 ∧ form σ J t (g b) = 0)
    (h : ∀ x, (∀ b, form σ J x (e b) = 0 ∧ form σ J x (g b) = 0) → form σ J x t = 0) : t = 0 := by sorry
