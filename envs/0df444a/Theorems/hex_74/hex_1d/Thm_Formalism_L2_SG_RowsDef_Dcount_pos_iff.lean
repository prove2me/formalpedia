-- Prove2me | Theorems.hex_74.hex_1d.Thm_Formalism_L2_SG_RowsDef_Dcount_pos_iff
-- name    : Formalism.L2.SG.RowsDef.Dcount_pos_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:47:49.261041+00:00
-- url     : https://prove2.me/theorems/741d5731-b503-5d84-9c9b-9006db4c580d
-- title:
--   Rows Def: Dcount pos iff
-- statement:
--   The Rows Def construction uses the Dcount pos iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/RowsDef.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/RowsDef.lean#L111-L115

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

theorem Formalism.L2.SG.RowsDef.Dcount_pos_iff (hinj : Function.Injective (evAt I μf fund σs R Re w₀))
    (hran : LinearMap.range (evAt I μf fund σs R Re w₀) = HH I μf fund Re T)
    [hfin : FiniteDimensional ℂ (HH I μf fund Re T)] :
    0 < I.Dcount σs μf fund R Re ↔ HH I μf fund Re T ≠ ⊥ := by sorry
