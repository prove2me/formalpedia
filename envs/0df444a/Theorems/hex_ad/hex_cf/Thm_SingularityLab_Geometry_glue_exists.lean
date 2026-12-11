-- Prove2me | Theorems.hex_ad.hex_cf.Thm_SingularityLab_Geometry_glue_exists
-- name    : SingularityLab.Geometry.glue_exists
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-11T09:23:34.594406+00:00
-- url     : https://prove2.me/theorems/adcf9c5e-e553-5eb0-80c3-e21b3dac86c0
-- title:
--   glue exists
-- statement:
--   **Gluing of local solutions.**  `Q f t` is a germ property of `f` at `t` ("`f` solves the
--   equation at `t`"), `init f t` a germ functional (initial data).  If on a neighbourhood interval of
--   every point of `I` there are solutions with arbitrary data at any of its points, and solutions on
--   connected subintervals are determined by their data at one point, then there are global solutions on
--   the connected open `I` with arbitrary data.
--
--   This supporting theorem retains the frozen source's complete quantified statement and all of its hypotheses. It is a proof dependency of the C² singularity-theorem development, rather than an additional mission assumption.
--
--   Exact quantified source type:
--   ```lean
--   ∀ {α : Type u_1} {β : Type u_2} {I : Set ℝ},
--     IsPreconnected I →
--       ∀ (Q : (ℝ → α) → ℝ → Prop) (init : (ℝ → α) → ℝ → β),
--         (∀ {f g : ℝ → α} {t : ℝ}, f =ᶠ[nhds t] g → Q f t → Q g t) →
--           (∀ {f g : ℝ → α} {t : ℝ}, f =ᶠ[nhds t] g → init f t = init g t) →
--             (∀ t ∈ I,
--                 ∃ K,
--                   IsOpen K ∧
--                     IsPreconnected K ∧ t ∈ K ∧ K ⊆ I ∧ ∀ s ∈ K, ∀ (b : β), ∃ f, (∀ r ∈ K, Q f r) ∧ init f s = b) →
--               (∀ {K : Set ℝ} {f g : ℝ → α},
--                   IsOpen K →
--                     IsPreconnected K →
--                       K ⊆ I → (∀ r ∈ K, Q f r) → (∀ r ∈ K, Q g r) → ∀ s ∈ K, init f s = init g s → Set.EqOn f g K) →
--                 ∀ {t₀ : ℝ}, t₀ ∈ I → ∀ (b : β), ∃ f, (∀ r ∈ I, Q f r) ∧ init f t₀ = b
--   ```
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/AlongODE.lean, SingularityLab.Geometry.glue_exists, lines 56–132. The exact source statement and its genuine source proof are transferred without adding hypotheses. Intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/AlongODE.lean#L56-L132. GitHub mirror push has not been confirmed and is tracked separately.

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false
namespace SingularityLab.Geometry
end SingularityLab.Geometry
open SingularityLab
open SingularityLab.Geometry
open ContinuousLinearMap Filter Topology Set Manifold
variable {α β : Type*}

theorem SingularityLab.Geometry.glue_exists {I : Set ℝ} (hIc : IsPreconnected I) (Q : (ℝ → α) → ℝ → Prop)
    (init : (ℝ → α) → ℝ → β) (hQ : ∀ {f g : ℝ → α} {t : ℝ}, f =ᶠ[𝓝 t] g → Q f t → Q g t)
    (hinit : ∀ {f g : ℝ → α} {t : ℝ}, f =ᶠ[𝓝 t] g → init f t = init g t)
    (hex : ∀ t ∈ I, ∃ K, IsOpen K ∧ IsPreconnected K ∧ t ∈ K ∧ K ⊆ I ∧
      ∀ s ∈ K, ∀ b, ∃ f, (∀ r ∈ K, Q f r) ∧ init f s = b)
    (huniq : ∀ {K : Set ℝ} {f g : ℝ → α}, IsOpen K → IsPreconnected K → K ⊆ I →
      (∀ r ∈ K, Q f r) → (∀ r ∈ K, Q g r) → ∀ s ∈ K, init f s = init g s → EqOn f g K)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (b : β) : ∃ f, (∀ r ∈ I, Q f r) ∧ init f t₀ = b := by sorry
