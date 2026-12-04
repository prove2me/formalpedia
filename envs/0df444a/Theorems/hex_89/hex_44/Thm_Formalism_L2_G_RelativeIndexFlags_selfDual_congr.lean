-- Prove2me | Theorems.hex_89.hex_44.Thm_Formalism_L2_G_RelativeIndexFlags_selfDual_congr
-- name    : Formalism.L2.G.RelativeIndexFlags.selfDual_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:15.551482+00:00
-- url     : https://prove2.me/theorems/8944039a-c0c6-5588-a4e6-28ff60093a5e
-- title:
--   Relative Index Flags: self Dual congr
-- statement:
--   The Relative Index Flags construction uses the self Dual congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/SelfDualCongr.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/SelfDualCongr.lean#L19-L25

import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
import Definitions.hex_6e.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RestGramW
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  {σ : E →ₐ[F] E} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}

theorem Formalism.L2.G.RelativeIndexFlags.selfDual_congr (v : HeightOneSpectrum (𝓞 F)) {L L' : Submodule (𝓞 E) (Fin n → E)}
    (h : latS (F := F) (v.adicCompletion F) (intV E v) L = latS (F := F) (v.adicCompletion F) (intV E v) L')
    (hs : SelfDualAt σ J v L) : SelfDualAt σ J v L' := by sorry
