-- Prove2me | Theorems.hex_be.hex_8e.Thm_GroundTheory_Automorphic_Spherical_psiN_conj_unipC
-- name    : GroundTheory.Automorphic.Spherical.psiN_conj_unipC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:47:11.298655+00:00
-- url     : https://prove2.me/theorems/be8e45ce-9f5d-5c0e-b4ed-01330d93e429
-- title:
--   Spherical: psi N conj unip C
-- statement:
--   The Spherical construction uses the psi N conj unip C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittaker.lean#L186-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittaker.lean#L186-L216

import Mathlib
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue''

theorem GroundTheory.Automorphic.Spherical.psiN_conj_unipC (ψ₀ : AddChar F ℂ) (l : Fin n → ℤ) (S : Finset (Fin n)) (c : Pairs S → 𝓀[F]) :
    Whittaker.psiN ψ₀ (torusPow F n l * unipC S c * torusPow F n (-l)) =
      ∏ p : Pairs S, if (p.1.2 : ℕ) = p.1.1 + 1 then
        ψ₀ (π ^ (l p.1.1 - l p.1.2) * ((residueLift F (c p) : 𝒪[F]) : F)) else 1 := by sorry
