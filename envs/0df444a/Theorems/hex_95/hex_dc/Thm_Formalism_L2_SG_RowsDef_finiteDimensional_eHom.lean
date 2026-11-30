-- Prove2me | Theorems.hex_95.hex_dc.Thm_Formalism_L2_SG_RowsDef_finiteDimensional_eHom
-- name    : Formalism.L2.SG.RowsDef.finiteDimensional_eHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:43:55.718313+00:00
-- url     : https://prove2.me/theorems/95dc678b-8577-57b1-aba1-3f2f63287ee9
-- title:
--   Rows Def: finite Dimensional e Hom
-- statement:
--   The Rows Def construction uses the finite Dimensional e Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/RowsDef.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/RowsDef.lean#L105-L109

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsDef
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
variable {I : AutInst} {μf : Measure I.Gf} [SigmaFinite μf] {fund : Set I.GA}
  {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  {σs : I.Ginf → (Hs →L[ℂ] Hs)} {R : I.GA → (I.L2 μf fund →L[ℂ] I.L2 μf fund)}
  {Re T : I.L2 μf fund →L[ℂ] I.L2 μf fund} {w₀ : Hs}

theorem Formalism.L2.SG.RowsDef.finiteDimensional_eHom (hinj : Function.Injective (evAt I μf fund σs R Re w₀))
    (hran : LinearMap.range (evAt I μf fund σs R Re w₀) = HH I μf fund Re T)
    [hfin : FiniteDimensional ℂ (HH I μf fund Re T)] :
    FiniteDimensional ℂ (I.eHom σs μf fund R Re) := by sorry
