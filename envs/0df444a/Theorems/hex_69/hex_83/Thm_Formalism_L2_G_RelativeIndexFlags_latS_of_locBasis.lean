-- Prove2me | Theorems.hex_69.hex_83.Thm_Formalism_L2_G_RelativeIndexFlags_latS_of_locBasis
-- name    : Formalism.L2.G.RelativeIndexFlags.latS_of_locBasis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:28:27.552027+00:00
-- url     : https://prove2.me/theorems/6983563d-8928-5b0c-b666-233c2a115291
-- title:
--   Relative Index Flags: lat S of loc Basis
-- statement:
--   The Relative Index Flags construction uses the lat S of loc Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L117-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L117-L127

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

theorem Formalism.L2.G.RelativeIndexFlags.latS_of_locBasis {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 F) ∈ v.asIdeal) (Ld : Submodule (𝓞 E) (Fin n → E))
    (B : GL (Fin n) E) (hB : IsLocBasis p (Ld : Set (Fin n → E)) B) :
    latS (F := F) (v.adicCompletion F) (intV E v) Ld = latS (F := F) (v.adicCompletion F) (intV E v) (latB B) := by sorry
