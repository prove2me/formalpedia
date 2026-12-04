-- Prove2me | Theorems.hex_c6.hex_8d.Thm_Formalism_IndefR_NX_bsupOfIff
-- name    : Formalism.IndefR.NX.bsupOfIff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:45:03.442136+00:00
-- url     : https://prove2.me/theorems/c68d4601-fd0b-5bbc-9e65-83d188608ef7
-- title:
--   NX: bsup Of Iff
-- statement:
--   The NX construction uses the bsup Of Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/RatDatOfReal.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/RatDatOfReal.lean#L71-L74

import Definitions.hex_ca.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_Objects
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_b6.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_RatDatOfReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
open Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : Formalism.L2.DIV.FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option synthInstance.maxHeartbeats 400000

theorem Formalism.IndefR.NX.bsupOfIff {O M N : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [AddCommGroup N] [Module O M] [Module O N]
    (e : M →+ N) (B : Submodule O M) (B' : Submodule O N) (h : ∀ x, x ∈ B ↔ e x ∈ B') :
    ∃ c : O, c ≠ 0 ∧ (∀ x, x ∈ B → c • e x ∈ B') ∧ (∀ x, e x ∈ B' → c • x ∈ B) := by sorry
