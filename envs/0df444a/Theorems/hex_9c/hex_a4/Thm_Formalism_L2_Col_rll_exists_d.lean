-- Prove2me | Theorems.hex_9c.hex_a4.Thm_Formalism_L2_Col_rll_exists_d
-- name    : Formalism.L2.Col.rll_exists_d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:00:06.351091+00:00
-- url     : https://prove2.me/theorems/9ca43204-7224-5253-9e03-ef1c178e2b0b
-- title:
--   Col: rll exists d
-- statement:
--   The Col construction uses the rll exists d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLoc.lean#L441-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLoc.lean#L441-L458

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))

theorem Formalism.L2.Col.rll_exists_d (v : HeightOneSpectrum (𝓞 F)) (hT : v ∉ plUnder F ST) :
    ∃ d : 𝓞 F, d ∉ v.asIdeal ∧ ∀ P ∈ ST, algebraMap (𝓞 F) (𝓞 E) d ∈ P.asIdeal := by sorry
