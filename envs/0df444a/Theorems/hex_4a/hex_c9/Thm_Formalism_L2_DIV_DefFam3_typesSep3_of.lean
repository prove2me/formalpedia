-- Prove2me | Theorems.hex_4a.hex_c9.Thm_Formalism_L2_DIV_DefFam3_typesSep3_of
-- name    : Formalism.L2.DIV.DefFam3.typesSep3_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:17:35.801366+00:00
-- url     : https://prove2.me/theorems/4ac9473d-2d1d-585e-b9d8-730e78965939
-- title:
--   Def Fam3: types Sep3 of
-- statement:
--   The Def Fam3 construction uses the types Sep3 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L424-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L424-L433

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

theorem Formalism.L2.DIV.DefFam3.typesSep3_of (hc : Col.PairComm (F3.F.R F3.F.μ0).op) (hsep2 : F3.F.TypesSep) (hI : F3.TrISep) :
    F3.TypesSep3 := by sorry
