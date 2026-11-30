-- Prove2me | Theorems.hex_d5.hex_e5.Thm_Formalism_L2_Pj_CurveInj_coeff_eq_zero
-- name    : Formalism.L2.Pj.CurveInj.coeff_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:43:37.438589+00:00
-- url     : https://prove2.me/theorems/d5e55790-0d34-5a5b-bcc6-de6911ccc448
-- title:
--   Curve Inj: coeff eq zero
-- statement:
--   The Curve Inj construction uses the coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveInj.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/CurveInj.lean#L23-L37

import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
open Formalism.L2.Pj.CurveInj

theorem Formalism.L2.Pj.CurveInj.coeff_eq_zero {K Kl K' C : Type*} [Field K] [Field Kl] [Field K'] [Algebra K Kl] [Algebra Kl K']
    [AddCommGroup C] [Module K C] {κ : Type*} [Fintype κ] (b : Module.Basis κ K C)
    {ι : Type*} (Ω : ι → Type*) [∀ Z, AddCommGroup (Ω Z)] [∀ Z, Module K (Ω Z)]
    (ev : ∀ Z, C →ₗ[K] Ω Z) (hev : ∀ F : C, (∀ Z, ev Z F = 0) → F = 0)
    (c : κ → K') (hc : ∀ Z, ∑ i, c i ⊗ₜ[Kl] ((1 : Kl) ⊗ₜ[K] ev Z (b i)) = 0) : c = 0 := by sorry
