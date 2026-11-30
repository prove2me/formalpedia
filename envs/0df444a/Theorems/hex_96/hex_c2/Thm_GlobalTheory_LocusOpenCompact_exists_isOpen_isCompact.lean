-- Prove2me | Theorems.hex_96.hex_c2.Thm_GlobalTheory_LocusOpenCompact_exists_isOpen_isCompact
-- name    : GlobalTheory.LocusOpenCompact.exists_isOpen_isCompact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:51:24.888411+00:00
-- url     : https://prove2.me/theorems/96c20b9f-4c15-5e67-91f2-66f4beac67cb
-- title:
--   Locus Open Compact: exists is Open is Compact
-- statement:
--   The Locus Open Compact construction uses the exists is Open is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsClosedZeroLocusGL.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsClosedZeroLocusGL.lean#L33-L40

import Mathlib
import Definitions.hex_01.hex_c8.Def_Formalism_UnipotentAdelicQuotients_ClassNumberFinite
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_36.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsClosedZeroLocusGL
import Theorems.hex_6e.hex_2f.Thm_GlobalTheory_GLIntegral_exists_isOpen_isCompact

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

theorem GlobalTheory.LocusOpenCompact.exists_isOpen_isCompact : ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (S : Set (MvPolynomial (Fin n × Fin n) F)) (hS : HeckeCharacterZeroLocus.IsGroupLocus S), ∃ U : Subgroup (HeckeCharacterZeroLocus.locusSubgroup S hS (FiniteAdeleRing (𝓞 F) F)), IsOpen (U : Set (HeckeCharacterZeroLocus.locusSubgroup S hS (FiniteAdeleRing (𝓞 F) F))) ∧ IsCompact (U : Set (HeckeCharacterZeroLocus.locusSubgroup S hS (FiniteAdeleRing (𝓞 F) F))) := by sorry
