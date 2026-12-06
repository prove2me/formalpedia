-- Prove2me | Theorems.hex_69.hex_ac.Thm_GlobalTheory_IsoCompl_core
-- name    : GlobalTheory.IsoCompl.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:46:30.400296+00:00
-- url     : https://prove2.me/theorems/69ac47d0-b6b1-502b-9c01-955544f00e52
-- title:
--   Iso Compl: core
-- statement:
--   The Iso Compl construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L116-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsRationalComplementIsotropicSandwich.lean#L116-L261

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalComplementIsotropicSandwich
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoCompl
variable {E R : Type} [Field E] [CommRing R] {w v a b : ℕ}

theorem GlobalTheory.IsoCompl.core (ι : E →+* R) (P : Matrix (Fin w) (Fin a) E) (Q : Matrix (Fin b) (Fin v) E)
    (A : Matrix (Fin a) (Fin w) E) (C : Matrix (Fin v) (Fin b) E)
    (A' : Matrix (Fin w) (Fin a) E) (C' : Matrix (Fin b) (Fin v) E)
    (P' : Matrix (Fin a) (Fin w) E) (Q' : Matrix (Fin v) (Fin b) E)
    (hA : A * A' = 1) (hC : C' * C = 1) (hP : P' * P = 1) (hQ : Q * Q' = 1)
    (hiso : ∀ y : Matrix (Fin a) (Fin b) E, A * (P * y * Q) * C = 0) :
    ∃ (k : ℕ) (B : Fin k → Matrix (Fin w) (Fin v) E),
      (∀ i, A * B i * C = 0) ∧
      (∀ κ : Matrix (Fin w) (Fin v) E, A * κ * C = 0 →
        ∃ (c : Fin k → E) (y : Matrix (Fin a) (Fin b) E), κ = ∑ i, c i • B i + P * y * Q) ∧
      (∀ x : Matrix (Fin w) (Fin v) R, A.map ι * x * C.map ι = 0 →
        ∃ (z : Fin k → R) (y : Matrix (Fin a) (Fin b) R), x = ∑ i, z i • (B i).map ι + P.map ι * y * Q.map ι) ∧
      (∀ (z : Fin k → R) (y : Matrix (Fin a) (Fin b) R),
        ∑ i, z i • (B i).map ι + P.map ι * y * Q.map ι = 0 → z = 0 ∧ y = 0) ∧
      (∀ (z : Fin k → R) (y : Matrix (Fin a) (Fin b) R) (γ : Matrix (Fin w) (Fin v) E),
        ∑ i, z i • (B i).map ι + P.map ι * y * Q.map ι = γ.map ι →
          (∃ c : Fin k → E, z = ι ∘ c) ∧ ∃ y₀ : Matrix (Fin a) (Fin b) E, y = y₀.map ι) := by sorry
