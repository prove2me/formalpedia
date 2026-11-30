-- Prove2me | Theorems.hex_98.hex_7c.Thm_GlobalTheory_LocusOpenCompact_isClosed_zeroLocusGL
-- name    : GlobalTheory.LocusOpenCompact.isClosed_zeroLocusGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:36:16.792158+00:00
-- url     : https://prove2.me/theorems/987c03bc-7f03-565a-9349-bd9c39426a0b
-- title:
--   Locus Open Compact: is Closed zero Locus GL
-- statement:
--   The Locus Open Compact construction uses the is Closed zero Locus GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsClosedZeroLocusGL.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsClosedZeroLocusGL.lean#L18-L31

import Mathlib
import Definitions.hex_01.hex_c8.Def_Formalism_UnipotentAdelicQuotients_ClassNumberFinite
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_36.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsClosedZeroLocusGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.LocusOpenCompact

theorem GlobalTheory.LocusOpenCompact.isClosed_zeroLocusGL {F : Type} [Field F] {n : ℕ}
    (S : Set (MvPolynomial (Fin n × Fin n) F)) (A : Type) [CommRing A] [Algebra F A]
    [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] :
    IsClosed (HeckeCharacterZeroLocus.zeroLocusGL S A) := by sorry
