-- Prove2me | Theorems.hex_70.hex_29.Thm_Formalism_L2_DIV_DefFam3_toSub2_stable
-- name    : Formalism.L2.DIV.DefFam3.toSub2_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:19:21.120239+00:00
-- url     : https://prove2.me/theorems/70290424-3386-51e3-b3bd-8ae0027d7b4f
-- title:
--   Def Fam3: to Sub2 stable
-- statement:
--   The Def Fam3 construction uses the to Sub2 stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L353-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L353-L361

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
variable {F3}

theorem Formalism.L2.DIV.DefFam3.toSub2_stable {Zs : DefSub F3.amb3} (hst : Zs.Stable) : (F3.toSub2 Zs).Stable := by sorry
