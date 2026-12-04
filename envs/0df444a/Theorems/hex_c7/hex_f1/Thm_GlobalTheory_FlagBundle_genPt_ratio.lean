-- Prove2me | Theorems.hex_c7.hex_f1.Thm_GlobalTheory_FlagBundle_genPt_ratio
-- name    : GlobalTheory.FlagBundle.genPt_ratio
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:23:17.24952+00:00
-- url     : https://prove2.me/theorems/c7f1563f-3869-5b0a-bf82-1f1ba8f8279f
-- title:
--   Flag Bundle: gen Pt ratio
-- statement:
--   The Flag Bundle construction uses the gen Pt ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsProjectiveBundleOfLatticeIsProjOver.lean#L62-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsProjectiveBundleOfLatticeIsProjOver.lean#L62-L93

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_72.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjBundleClosure
import Definitions.hex_f7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProjectiveBundleOfLatticeIsProjOver
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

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
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {Ω : Type} [Field Ω] {J : Type} [Fintype J] [DecidableEq J]

theorem GlobalTheory.FlagBundle.genPt_ratio (j₀ : J) (B : Matrix J J Ω) (hB : B.det ≠ 0) (i : J) :
    (B.map (algebraMap Ω _)).mulVec (genPt Ω j₀) i ≠ 0 ∧ AlgebraicIndependent Ω fun j : {j // j ≠ i} =>
      (B.map (algebraMap Ω _)).mulVec (genPt Ω j₀) j.1 / (B.map (algebraMap Ω _)).mulVec (genPt Ω j₀) i := by sorry
