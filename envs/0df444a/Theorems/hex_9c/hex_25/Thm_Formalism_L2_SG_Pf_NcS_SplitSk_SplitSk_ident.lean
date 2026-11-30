-- Prove2me | Theorems.hex_9c.hex_25.Thm_Formalism_L2_SG_Pf_NcS_SplitSk_SplitSk_ident
-- name    : Formalism.L2.SG.Pf.NcS.SplitSk.SplitSk_ident
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:43:37.310129+00:00
-- url     : https://prove2.me/theorems/9c25cfbd-a266-5a3c-bfd5-9762de613437
-- title:
--   Split Sk: Split Sk ident
-- statement:
--   The Split Sk construction uses the Split Sk ident property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSSplitSk.lean#L137-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSSplitSk.lean#L137-L274

import Mathlib
import Definitions.hex_f0.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSplitS
import Definitions.hex_75.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplitSk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.SplitSk
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes Formalism.L2.SG.LocVol
  NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {P : Frame E n r}

theorem Formalism.L2.SG.Pf.NcS.SplitSk.SplitSk_ident (MG : MeasG σ J r) (MW : MeasW σ J P) (νH : Measure (Fin (r + 1 + r) → Fin n → AF F ⊗[F] E))
    (Λ : Set (Fin n → E)) (hsplit : Measurable (splitA σ J))
    (hsurj : ∀ (g₁ : HA (Ainf F) σ J) (g₂ : HA (Af F) σ J), ∃ g, splitA σ J g = (g₁, g₂))
    (hproj : ∀ (g : HA (AF F) σ J) (X : Fin (r + 1 + r) → Fin n → AF F ⊗[F] E),
      projInf (g • X) = (splitA σ J g).1 • projInf X ∧ projFin (g • X) = (splitA σ J g).2 • projFin X)
    (hrat : projInf (ratTup (F := F) (AF F) (tupH P)) = ratTup (Ainf F) (tupH P) ∧
      projFin (ratTup (F := F) (AF F) (tupH P)) = ratTup (Af F) (tupH P))
    (hinj : ∀ X Y : Fin (r + 1 + r) → Fin n → AF F ⊗[F] E, projInf X = projInf Y → projFin X = projFin Y → X = Y)
    (hmulF : ∀ g : HA (Af F) σ J, Measurable (fun h : HA (Af F) σ J => g * h))
    (hmulI : ∀ g : HA (Ainf F) σ J, Measurable (fun h : HA (Ainf F) σ J => g * h))
    [SFinite MG.μGinf] [SFinite MG.μGf] [SFinite (amb MW.μHinf)] [SFinite (amb MW.μHf)]
    (hK : MeasurableSet (Kf σ J Λ : Set (HA (Af F) σ J)))
    (hG : MG.IsTextNorm) (hW : MW.IsTextNorm)
    (hC : IsCompatT F E σ n J (tupH P) MG.μG MW.μH νH)
    (fibI : Measure (Fin (r + 1 + r) → Fin n → Ainf F ⊗[F] E)) (w : ENNReal)
    (hdec : ∀ A : (Fin (r + 1 + r) → Fin n → Ainf F ⊗[F] E) → ENNReal,
      ∫⁻ y, A (projInf y) * {X : Fin (r + 1 + r) → Fin n → Af F ⊗[F] E |
        ∃ k ∈ Kf σ J Λ, X = k • ratTup (Af F) (tupH P)}.indicator 1 (projFin y) ∂νH = w * ∫⁻ z, A z ∂fibI)
    (hc : MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) ≠ ⊤)
    (f : HA (Ainf F) σ J → ENNReal) (hf : Measurable f)
    (s : (Fin (r + 1 + r) → Fin n → Ainf F ⊗[F] E) → HA (Ainf F) σ J)
    (hs : ∀ y, (∃ g : HA (Ainf F) σ J, g • ratTup (F := F) (Ainf F) (tupH P) = y) →
      s y • ratTup (F := F) (Ainf F) (tupH P) = y) :
    (∫⁻ g, f g ∂MG.μGinf) * MG.μGf (Kf σ J Λ) =
      MW.μHf (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) *
        (w * ∫⁻ y, ∫⁻ h', f (s y * (h' : HA (Ainf F) σ J)) ∂MW.μHinf ∂fibI) := by sorry
