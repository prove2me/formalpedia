-- Prove2me | Theorems.hex_99.hex_25.Thm_GlobalTheory_LatticeIndex_incl_mulVec
-- name    : GlobalTheory.LatticeIndex.incl_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:59:57.572434+00:00
-- url     : https://prove2.me/theorems/9925d0d3-dc1e-5d83-a284-5565db5cd30f
-- title:
--   Lattice Index: incl mul Vec
-- statement:
--   The Lattice Index construction uses the incl mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/IndexRangeMatrix.lean#L72-L75

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.LatticeIndex.incl_mulVec (m : Matrix (Fin n) (Fin n) (𝓞 E)) (v : Fin n → 𝓞 E) :
    incl E n (m.mulVec v) = (m.map (algebraMap (𝓞 E) E)).mulVec (incl E n v) := by sorry
