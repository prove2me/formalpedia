-- Prove2me | Theorems.hex_9c.hex_90.Thm_Formalism_IndefR_CxPass_Sand_gaMat_mem
-- name    : Formalism.IndefR.CxPass.Sand.gaMat_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:34:44.480294+00:00
-- url     : https://prove2.me/theorems/9c907849-c85f-50e6-8565-22093b6382ad
-- title:
--   Sand: ga Mat mem
-- statement:
--   The Sand construction uses the ga Mat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassSand.lean#L173-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassSand.lean#L173-L188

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
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.Sand
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0)

theorem Formalism.IndefR.CxPass.Sand.gaMat_mem {V : Submodule K (Fin B.S.dim → K)} (hV : ∀ g : G, ∀ x ∈ V, B.S.actMat B.r g *ᵥ x ∈ V)
    (a : MonoidAlgebra K G) {x : Fin B.S.dim → K} (hx : x ∈ V) : B.S.gaMat B.r a *ᵥ x ∈ V := by sorry
