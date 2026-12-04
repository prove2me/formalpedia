-- Prove2me | Theorems.hex_a5.hex_a6.Thm_Formalism_L2_G_RelativeIndexFlags_pair_int
-- name    : Formalism.L2.G.RelativeIndexFlags.pair_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:23:27.712612+00:00
-- url     : https://prove2.me/theorems/a5a6c534-1dbe-5e5d-9090-a5e113f26cb6
-- title:
--   Relative Index Flags: pair int
-- statement:
--   The Relative Index Flags construction uses the pair int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L162-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L162-L177

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)

theorem Formalism.L2.G.RelativeIndexFlags.pair_int (M : Submodule (𝓞 E) (Fin n → E)) (x : Fin n → E) (hx : x ∈ dualSet (σ : E →+* E) J M)
    (u : Fin n → E ⊗[F] v.adicCompletion F) (hu : u ∈ latS (F := F) (v.adicCompletion F) (intV E v) M) :
    hform (sigR σ (v.adicCompletion F)) (J.map (inclE (F := F) (v.adicCompletion F))) u
      (fun i => inclE (F := F) (v.adicCompletion F) (x i)) ∈ intV E v := by sorry
