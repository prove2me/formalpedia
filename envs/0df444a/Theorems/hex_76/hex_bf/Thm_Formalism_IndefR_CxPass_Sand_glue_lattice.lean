-- Prove2me | Theorems.hex_76.hex_bf.Thm_Formalism_IndefR_CxPass_Sand_glue_lattice
-- name    : Formalism.IndefR.CxPass.Sand.glue_lattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:34:45.679284+00:00
-- url     : https://prove2.me/theorems/76bfb463-f15a-53d6-bc45-6166b12ecae0
-- title:
--   Sand: glue lattice
-- statement:
--   The Sand construction uses the glue lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassSand.lean#L380-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassSand.lean#L380-L413

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_1d.hex_01.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_AuxStatement14
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_1f.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.IndefR.CxPass.Sand
variable {K : Type} [Field K] [NumberField K]

theorem Formalism.IndefR.CxPass.Sand.glue_lattice {D : ℕ} {T : Type} [Finite T] (t0 : T) (μ : HeightOneSpectrum (𝓞 K) → T)
    (L : T → Submodule (𝓞 K) (Fin D → K)) (hL : ∀ t, Submodule.IsLattice K (L t)) :
    Submodule.IsLattice K (glueLat fun w => L (μ w)) := by sorry
