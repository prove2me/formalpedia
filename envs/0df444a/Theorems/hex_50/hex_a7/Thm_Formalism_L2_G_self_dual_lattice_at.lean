-- Prove2me | Theorems.hex_50.hex_a7.Thm_Formalism_L2_G_self_dual_lattice_at
-- name    : Formalism.L2.G.self_dual_lattice_at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:13:52.942985+00:00
-- url     : https://prove2.me/theorems/50a75bd7-cd2a-5d15-b0e5-7d33e345be46
-- title:
--   G: self dual lattice at
-- statement:
--   The G construction uses the self dual lattice at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/SelfDualPI.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelCharts/SelfDualPI.lean#L9-L15

import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_d8.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SelfDualLoc
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G

theorem Formalism.L2.G.self_dual_lattice_at (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
    (Lb : Submodule (𝓞 E) (Fin n → E)) (T : ℕ) (hfin : Module.Finite (𝓞 E) Lb)
    (hint : ∀ x ∈ Lb, ∀ y ∈ Lb, Formalism.UG.hform (σ : E →+* E) J x y ∈ Formalism.UG.intOE E)
    (hdual : ∀ y : Fin n → E, (∀ x ∈ Lb, Formalism.UG.hform (σ : E →+* E) J x y ∈ Formalism.UG.intOE E) → (T : E) • y ∈ Lb)
    (hT : (T : 𝓞 F) ∉ v.asIdeal) : SelfDualAt σ J v Lb := by sorry
