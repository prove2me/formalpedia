-- Prove2me | Theorems.hex_88.hex_78.Thm_Formalism_L2_SG_Pf_TupOnto_levi_keeps
-- name    : Formalism.L2.SG.Pf.TupOnto.levi_keeps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:52:09.050125+00:00
-- url     : https://prove2.me/theorems/88785fc7-02e6-5463-a2e8-30a146edaa21
-- title:
--   Tup Onto: levi keeps
-- statement:
--   The Tup Onto construction uses the levi keeps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L297-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L297-L370

import Mathlib
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOnto
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
open Formalism.L2.SG.Saturated
variable {Λ : Submodule (𝓞 E) S.V} (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
  (e f : Fin r → S.V) (L : Submodule (𝓞 E) S.V)
  (hΛeq : Λ = latSpan aa e ⊔ L ⊔ latSpan (fun a => (aa a)⁻¹) f)
  (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
  (hL : ∀ x ∈ L, ∀ a, S.hT (e a) x = 0 ∧ S.hT (f a) x = 0)
  (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ o : 𝓞 E, (o : E) = S.hT x y)
include hΛeq hff hL hint

theorem Formalism.L2.SG.Pf.TupOnto.levi_keeps (hUn : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) (U : Matrix (Fin r) (Fin r) E)
    (hU0 : ∀ c b, b < c → U c b = 0) (hU1 : ∀ c, U c c = 1)
    (hg : ∀ c b, c < b → ∀ x ∈ (aa b : Submodule (𝓞 E) E), x * U c b ∈ (aa c : Submodule (𝓞 E) E))
    (ν : S.V ≃ₗ[E] S.V) (hiso : ∀ x y, S.hT (ν x) (ν y) = S.hT x y) (he : ∀ j, ν (e j) = ∑ c, U c j • e c)
    (hf : ∀ j, ν (f j) = ∑ c, (U.conjTranspose)⁻¹ c j • f c)
    (hfix : ∀ v, (∀ a, S.hT (f a) v = 0) → (∀ a, S.hT (e a) v = 0) → ν v = v) :
    ∀ v ∈ Λ, ν v ∈ Λ := by sorry
