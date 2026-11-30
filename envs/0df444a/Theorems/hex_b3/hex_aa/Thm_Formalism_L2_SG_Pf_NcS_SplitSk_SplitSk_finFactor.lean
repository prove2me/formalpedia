-- Prove2me | Theorems.hex_b3.hex_aa.Thm_Formalism_L2_SG_Pf_NcS_SplitSk_SplitSk_finFactor
-- name    : Formalism.L2.SG.Pf.NcS.SplitSk.SplitSk_finFactor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:43:32.261155+00:00
-- url     : https://prove2.me/theorems/b3aa747d-ac6b-5378-b3d2-f8512d53974b
-- title:
--   Split Sk: Split Sk fin Factor
-- statement:
--   The Split Sk construction uses the Split Sk fin Factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSSplitSk.lean#L87-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSSplitSk.lean#L87-L135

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

theorem Formalism.L2.SG.Pf.NcS.SplitSk.SplitSk_finFactor (Λ : Set (Fin n → E)) (μ : Measure (Hsub (Af F) σ J P)) (hμ : μ.IsHaarMeasure)
    (hmulF : ∀ g : HA (Af F) σ J, Measurable (fun h : HA (Af F) σ J => g * h))
    (hK : MeasurableSet (Kf σ J Λ : Set (HA (Af F) σ J))) (c2 : HA (Af F) σ J)
    (x : Fin (r + 1 + r) → Fin n → Af F ⊗[F] E) (hx : c2 • ratTup (F := F) (Af F) (tupH P) = x) :
    ∫⁻ h, (Kf σ J Λ : Set (HA (Af F) σ J)).indicator 1 (c2 * (h : HA (Af F) σ J)) ∂μ =
      μ (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) *
        {X : Fin (r + 1 + r) → Fin n → Af F ⊗[F] E | ∃ k ∈ Kf σ J Λ, X = k • ratTup (Af F) (tupH P)}.indicator 1 x := by sorry
