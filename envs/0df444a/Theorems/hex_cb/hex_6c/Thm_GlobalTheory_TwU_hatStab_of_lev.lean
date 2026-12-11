-- Prove2me | Theorems.hex_cb.hex_6c.Thm_GlobalTheory_TwU_hatStab_of_lev
-- name    : GlobalTheory.TwU.hatStab_of_lev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T21:07:13.881522+00:00
-- url     : https://prove2.me/theorems/cb6c872c-5dea-54e9-b1ff-e15febbc0848
-- title:
--   Tw U: hat Stab of lev
-- statement:
--   The Tw U construction uses the hat Stab of lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatAdXMulLev.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatAdXMulLev.lean#L13-L19

import Mathlib
import Definitions.hex_d4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLatBack
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatAdXMulLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwU
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TwU.hatStab_of_lev {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
    (S : StepLevel F E σ J T f bad) (κ : S.U) : HatStab S.Lb κ.1 := by sorry
