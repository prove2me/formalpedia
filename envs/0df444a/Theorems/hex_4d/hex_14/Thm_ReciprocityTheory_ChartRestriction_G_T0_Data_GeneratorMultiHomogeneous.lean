-- Prove2me | Theorems.hex_4d.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_GeneratorMultiHomogeneous
-- name    : ReciprocityTheory.ChartRestriction.G.T0.Data.GeneratorMultiHomogeneous
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T14:32:23.49294+00:00
-- url     : https://prove2.me/theorems/4d14734c-e6b9-4bd0-8c9e-5de9c83950c1
-- title:
--   Data: Generator Multi Homogeneous
-- statement:
--   The Data construction uses the Generator Multi Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/AdmissibleValuationPrimeUnique.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/AdmissibleValuationPrimeUnique.lean#L26-L30

import Definitions.hex_6f.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HtDefs
import Definitions.hex_db.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GaussHeights_GaussUniqueness_GaussUniquenessStatements_GaussUniquenessTheorem_HtGaussUniq
import Definitions.hex_63.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_UniformizerOfResidueIndep
import Definitions.hex_d1.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_GaussHeights_GaussGenericHeight_GaussGenericStatements_GaussGenericTheorem_HtGaussGen
import Definitions.hex_eb.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AdmissibleValuationPrimeUnique
import Theorems.hex_95.hex_5d.Thm_HtGaussGen
import Theorems.hex_df.hex_2e.Thm_HtGaussUniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)

theorem ReciprocityTheory.ChartRestriction.G.T0.Data.GeneratorMultiHomogeneous (hd : d.AxH 𝒜) (h : d.S1) (c : ι) :
    ∀ p ∈ d.HtOne, (∃ w, w ∈ d.GoodP c p) →
      ReciprocityTheory.MultiplicativeHeights.IsMultiHomogeneous (fun b : Fin (d.D + 1) => if b = 0 then 0 else d.dg (d.gen p))
        (d.gen p) := by sorry
