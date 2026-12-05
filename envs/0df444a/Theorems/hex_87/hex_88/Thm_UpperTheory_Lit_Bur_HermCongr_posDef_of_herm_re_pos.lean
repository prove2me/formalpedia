-- Prove2me | Theorems.hex_87.hex_88.Thm_UpperTheory_Lit_Bur_HermCongr_posDef_of_herm_re_pos
-- name    : UpperTheory.Lit.Bur.HermCongr.posDef_of_herm_re_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:20:22.569068+00:00
-- url     : https://prove2.me/theorems/8788dde6-f9ba-5872-927b-189f0753a555
-- title:
--   Herm Congr: pos Def of herm re pos
-- statement:
--   The Herm Congr construction uses the pos Def of herm re pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HermitianFormPosCongruentIdentity.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/HermitianFormPosCongruentIdentity.lean#L9-L16

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_32.hex_d2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HermitianFormPosCongruentIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.HermCongr
open scoped ComplexOrder

theorem UpperTheory.Lit.Bur.HermCongr.posDef_of_herm_re_pos {m : ℕ} {J₀ : Matrix (Fin m) (Fin m) ℂ} (hH : J₀ᴴ = J₀)
    (hp : ∀ x : Fin m → ℂ, x ≠ 0 → 0 < (Formalism.QuantumDeterminants.herm J₀ x x).re) : J₀.PosDef := by sorry
