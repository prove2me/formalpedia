-- Prove2me | Theorems.hex_ba.hex_24.Thm_GlobalTheory_Mem_Chr_finPartI_fst
-- name    : GlobalTheory.Mem.Chr.finPartI_fst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:56:40.664433+00:00
-- url     : https://prove2.me/theorems/ba24fdd6-0bd1-53db-a2f1-0adff6735ede
-- title:
--   Chr: fin Part I fst
-- statement:
--   The Chr construction uses the fin Part I fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsRationalUnitaryDeterminantMapRationalUnitaryTo.lean#L154-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsRationalUnitaryDeterminantMapRationalUnitaryTo.lean#L154-L154

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.Mem.Chr.finPartI_fst (a : Ideles L) : (finPartI L a : AdeleRing (𝓞 L) L).1 = 1 := by sorry
