-- Prove2me | Theorems.hex_ca.hex_9e.Thm_Formalism_L2_DIV_DefFam3_sameTypes_base3
-- name    : Formalism.L2.DIV.DefFam3.sameTypes_base3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:19:28.139932+00:00
-- url     : https://prove2.me/theorems/ca9e037e-0500-56b2-940b-abc41960d46b
-- title:
--   Def Fam3: same Types base3
-- statement:
--   The Def Fam3 construction uses the same Types base3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L374-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L374-L379

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.DefFam3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 I0 Ty T J : Type} [Fintype J] (F3 : DefFam3 K G Pl0 I0 Ty T J)

theorem Formalism.L2.DIV.DefFam3.sameTypes_base3 {s : ℕ} (h : F3.Ok3 s) (P : Subgroup G) (ψ : P →* Kˣ) {Zs : DefSub F3.amb3}
    (hin : Zs.InBlock) :
    (F3.F.R F3.F.μ0).Z0 (F3.F.lvl P ψ) (Zs.Z F3.F.μ0) ≤
      (F3.F.R F3.F.μ0).inV0 (F3.F.lvl P ψ) (Col.eigSum (F3.RI F3.F.μ0).opAll (F3.IsType3 (F3.RI F3.F.μ0) id)) := by sorry
