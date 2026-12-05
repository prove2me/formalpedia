-- Prove2me | Theorems.hex_9f.hex_24.Thm_GlobalTheory_St_G_SplitPrime_exists_two
-- name    : GlobalTheory.St.G.SplitPrime.exists_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:18:51.854984+00:00
-- url     : https://prove2.me/theorems/9f24ac37-630b-5670-bd13-5495542a35f5
-- title:
--   Split Prime: exists two
-- statement:
--   The Split Prime construction uses the exists two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmFieldSplitCompletelyPlaceStructure.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmFieldSplitCompletelyPlaceStructure.lean#L113-L125

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_03.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitCompletelyPlaceStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.SplitPrime
open Formalism.MainNotions.Gaps.LevGap Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.St.G.SplitPrime.exists_two (h2 : Module.finrank F E = 2) (p : ℕ) (hp : p.Prime) (hs : SplitsIn E p)
    (v : HeightOneSpectrum (𝓞 F)) (hv : (p : 𝓞 F) ∈ v.asIdeal) :
    ∃ w w' : v.asIdeal.primesOver (𝓞 E), w ≠ w' := by sorry
