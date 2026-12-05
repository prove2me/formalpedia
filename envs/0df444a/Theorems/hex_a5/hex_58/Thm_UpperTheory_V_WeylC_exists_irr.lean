-- Prove2me | Theorems.hex_a5.hex_58.Thm_UpperTheory_V_WeylC_exists_irr
-- name    : UpperTheory.V.WeylC.exists_irr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:43:45.727547+00:00
-- url     : https://prove2.me/theorems/a558ef61-a026-5524-b4d8-b149ef11e5af
-- title:
--   Weyl C: exists irr
-- statement:
--   The Weyl C construction uses the exists irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/ExistsTens.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/ExistsTens.lean#L14-L29

import Mathlib
import Definitions.hex_6a.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_FacApply
import Definitions.hex_5c.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_IrrSub
import Definitions.hex_58.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_QdetRect
import Definitions.hex_63.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_ExistsTens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh Topology
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem UpperTheory.V.WeylC.exists_irr {D : ℕ} (hD : 0 < D) (ρ : GL (Fin a) (Cinf E) →* Matrix (Fin D) (Fin D) ℂ) (hρ : IsReg ρ) (s : ℂ → ℂ)
    (hs : ∀ τ u, Formalism.REAL.qdet (eOf ρ τ) u = s u • 1) :
    ∃ Ξ : AlgRep E a, Ξ.d ≤ D ∧ ∀ τ u, Formalism.REAL.qdet (eOf Ξ.mat τ) u = s u • 1 := by sorry
