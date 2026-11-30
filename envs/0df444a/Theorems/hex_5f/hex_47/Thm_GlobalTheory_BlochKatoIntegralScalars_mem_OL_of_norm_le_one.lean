-- Prove2me | Theorems.hex_5f.hex_47.Thm_GlobalTheory_BlochKatoIntegralScalars_mem_OL_of_norm_le_one
-- name    : GlobalTheory.BlochKatoIntegralScalars.mem_OL_of_norm_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:48:52.3252+00:00
-- url     : https://prove2.me/theorems/5f477485-32b1-4b62-b7e9-65213762d500
-- title:
--   Bloch Kato Integral Scalars: mem OL of norm le one
-- statement:
--   The Bloch Kato Integral Scalars construction uses the mem OL of norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralOfNormLeOne.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralOfNormLeOne.lean#L22-L25

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.BlochKatoIntegralScalars
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.BlochKatoIntegralScalars.mem_OL_of_norm_le_one (K : Loc.FinExt l) (x : K.1) (h : ‖(x : PadicAlgCl l)‖ ≤ 1) :
    x ∈ Loc.OL K := by sorry
