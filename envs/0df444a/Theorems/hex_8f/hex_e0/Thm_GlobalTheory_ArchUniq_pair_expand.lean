-- Prove2me | Theorems.hex_8f.hex_e0.Thm_GlobalTheory_ArchUniq_pair_expand
-- name    : GlobalTheory.ArchUniq.pair_expand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:52:05.177204+00:00
-- url     : https://prove2.me/theorems/8fe0ea37-9aed-5943-a743-5b446746b8fd
-- title:
--   Arch Uniq: pair expand
-- statement:
--   The Arch Uniq construction uses the pair expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPairingCoordinatesSchrodingerFolland.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPairingCoordinatesSchrodingerFolland.lean#L17-L26

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_37.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPairingCoordinatesSchrodingerFolland
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap Matrix
open scoped RealInnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq
open GlobalTheory.RealWeil
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.ArchUniq.pair_expand {n : ℕ} (C : V ≃L[ℝ] EuclideanSpace ℝ (Fin n)) {P : V → V → ℝ} (hP : IsPairing P) (y b : V) :
    P y b = ∑ i, C y i * P (C.symm (EuclideanSpace.single i 1)) b := by sorry
