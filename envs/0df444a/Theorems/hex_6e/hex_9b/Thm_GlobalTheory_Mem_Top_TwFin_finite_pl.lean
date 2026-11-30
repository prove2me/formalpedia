-- Prove2me | Theorems.hex_6e.hex_9b.Thm_GlobalTheory_Mem_Top_TwFin_finite_pl
-- name    : GlobalTheory.Mem.Top.TwFin.finite_pl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:07.999504+00:00
-- url     : https://prove2.me/theorems/6e9bd7c6-fcb8-550c-9c8c-ecdea1a75143
-- title:
--   Tw Fin: finite pl
-- statement:
--   The Tw Fin construction uses the finite pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResCharConj.lean#L52-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResCharConj.lean#L52-L56

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_d1.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsFurther
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.TwFin

theorem GlobalTheory.Mem.Top.TwFin.finite_pl (B : Base) (s : Finset ℕ) : {w : B.places.Pl | B.places.resChar w ∈ s}.Finite := by sorry
