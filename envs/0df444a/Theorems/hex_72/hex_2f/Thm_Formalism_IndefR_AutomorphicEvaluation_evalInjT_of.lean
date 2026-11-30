-- Prove2me | Theorems.hex_72.hex_2f.Thm_Formalism_IndefR_AutomorphicEvaluation_evalInjT_of
-- name    : Formalism.IndefR.AutomorphicEvaluation.evalInjT_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:29:18.356167+00:00
-- url     : https://prove2.me/theorems/722f9ad1-49f4-5c5f-8e53-d4ebd9587102
-- title:
--   Automorphic Evaluation: eval Inj T of
-- statement:
--   The Automorphic Evaluation construction uses the eval Inj T of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SquareIntegrableTransfer.lean#L162-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SquareIntegrableTransfer.lean#L162-L185

import Definitions.hex_db.hex_d1.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieOf
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_7c.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_MeasurableMulGA
import Definitions.hex_ce.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransfer
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Formalism.L2.Theta Formalism.IndefR.Mult Formalism.L2.SG.RowDict
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.AutomorphicEvaluation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S : D.what₂.Tau → SPar}
variable {M : DSModel (D.sp.Y 0) S} {μ : Measure (GA D (D.sp.Y 0))} {𝓕 : Set (GA D (D.sp.Y 0))}
  {E : Submodule ℂ (MMap M)} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {G : GoodOp X} {ι : GA D (D.sp.Y 0) ≃* X.B.I.GA}
  {t : GA D (D.sp.Y 0)} {c : ℝ} {v₀ : M.Vec}

theorem Formalism.IndefR.AutomorphicEvaluation.evalInjT_of (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (J : Set (GA D (D.sp.Y 0)))
    (χ : GA D (D.sp.Y 0) → ℂ) (hE : E ≤ Mult θ M J χ) (hH : μ.IsHaarMeasure)
    (hF : IsFundamentalDomain (GQ (D.sp.Y 0)) 𝓕 μ) (hL : SquareIntegrableTransfer μ 𝓕 X ι t c) (hcpos : 0 < c)
    (hR : ResInjVec M E) (hv0 : ∀ τ, (v₀ τ : M.H τ) ≠ 0) (hL2 : ∀ T ∈ E, MemLp (T v₀) 2 (μ.restrict 𝓕)) :
    EvalInjT M E X ι t v₀ := by sorry
