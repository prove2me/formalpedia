-- Prove2me | Theorems.hex_63.hex_68.Thm_GlobalTheory_GLIntegral_isOpen_glSub
-- name    : GlobalTheory.GLIntegral.isOpen_glSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:38:47.980963+00:00
-- url     : https://prove2.me/theorems/6368d2ee-2b75-5405-a82a-3fd12d421ca2
-- title:
--   GLIntegral: is Open gl Sub
-- statement:
--   The GLIntegral construction uses the is Open gl Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsOpenIsCompact.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsIsOpenIsCompact.lean#L33-L39

import Mathlib
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Polynomial
open GlobalTheory GlobalTheory.GLIntegral
variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]
variable [TopologicalSpace A] [IsTopologicalRing A]
omit [IsTopologicalRing A]

theorem GlobalTheory.GLIntegral.isOpen_glSub (S : Subring A) (hS : IsOpen (S : Set A)) :
    IsOpen (glSub (ι := ι) S : Set (GL ι A)) := by sorry
