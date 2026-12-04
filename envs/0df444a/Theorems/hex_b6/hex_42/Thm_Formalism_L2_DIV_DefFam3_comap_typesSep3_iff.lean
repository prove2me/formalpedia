-- Prove2me | Theorems.hex_b6.hex_42.Thm_Formalism_L2_DIV_DefFam3_comap_typesSep3_iff
-- name    : Formalism.L2.DIV.DefFam3.comap_typesSep3_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:16:18.843316+00:00
-- url     : https://prove2.me/theorems/b642cec7-fb8e-5cbd-9967-a36cefdddfdc
-- title:
--   Def Fam3: comap types Sep3 iff
-- statement:
--   The Def Fam3 construction uses the comap types Sep3 iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L55-L60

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
open Formalism.L2.DIV.DefFam3
variable {I0 Ty T T' J : Type} (F3 : DefFam3 K G Pl0 I0 Ty T J)

theorem Formalism.L2.DIV.DefFam3.comap_typesSep3_iff [Fintype J] {f : T' → T} {μ0' : T'} (hμ : f μ0' = F3.F.μ0) :
    (F3.comap f μ0').TypesSep3 ↔ F3.TypesSep3 := by sorry
