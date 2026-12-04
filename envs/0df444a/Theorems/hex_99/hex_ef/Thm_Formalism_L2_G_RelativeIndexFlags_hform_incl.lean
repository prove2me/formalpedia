-- Prove2me | Theorems.hex_99.hex_ef.Thm_Formalism_L2_G_RelativeIndexFlags_hform_incl
-- name    : Formalism.L2.G.RelativeIndexFlags.hform_incl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:28:35.820325+00:00
-- url     : https://prove2.me/theorems/99ef3580-0e8d-52aa-8128-05fd59e26114
-- title:
--   Relative Index Flags: hform incl
-- statement:
--   The Relative Index Flags construction uses the hform incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L155-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L155-L160

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Theorems.hex_ee.hex_38.Thm_PI_SelfDualLoc_W_hform_incl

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

theorem Formalism.L2.G.RelativeIndexFlags.hform_incl (y x : Fin n → E) :
    hform (sigR σ (v.adicCompletion F)) (J.map (inclE (F := F) (v.adicCompletion F)))
      (fun i => inclE (F := F) (v.adicCompletion F) (y i)) (fun i => inclE (F := F) (v.adicCompletion F) (x i)) =
      inclE (F := F) (v.adicCompletion F) (hform (σ : E →+* E) J y x) := by sorry
