-- Prove2me | Theorems.hex_c1.hex_b1.Thm_Formalism_L2_DIV_FamIn3_family_inputs_comap_eq
-- name    : Formalism.L2.DIV.FamIn3.family_inputs_comap_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:17:35.905604+00:00
-- url     : https://prove2.me/theorems/c1b18332-0e68-53ce-80c0-238198eb5745
-- title:
--   Fam In3: family inputs comap eq
-- statement:
--   The Fam In3 construction uses the family inputs comap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L109-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L109-L109

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
open Formalism.L2.DIV.FamIn3
variable {I0 Ty T T' : Type} {m : ℕ} (A3 : FamIn3 K G Pl0 I0 Ty T m)

theorem Formalism.L2.DIV.FamIn3.family_inputs_comap_eq (f : T' → T) (μ0' : T') : (A3.comap f μ0').fam3 = A3.fam3.comap f μ0' := by sorry
