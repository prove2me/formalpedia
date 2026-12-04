-- Prove2me | Theorems.hex_8b.hex_9a.Thm_GlobalTheory_AdIsom_Unglue_star_mem
-- name    : GlobalTheory.AdIsom.Unglue.star_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:57:16.97446+00:00
-- url     : https://prove2.me/theorems/8b9ab631-ec05-53d8-8027-0281e20d2fc0
-- title:
--   Unglue: star mem
-- statement:
--   The Unglue construction uses the star mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PrimitiveLatticeGluedFromIntersection.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PrimitiveLatticeGluedFromIntersection.lean#L31-L34

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_45.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsTer
import Definitions.hex_b4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrimitiveLatticeGluedFromIntersection
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.Unglue

theorem GlobalTheory.AdIsom.Unglue.star_mem {E : Type} [Field E] [NumberField E] [StarRing E] {a : E}
    (h : a ∈ (algebraMap (𝓞 E) E).range) : star a ∈ (algebraMap (𝓞 E) E).range := by sorry
