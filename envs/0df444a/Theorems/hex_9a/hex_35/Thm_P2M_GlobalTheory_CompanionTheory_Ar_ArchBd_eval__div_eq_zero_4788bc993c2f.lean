-- Prove2me | Theorems.hex_9a.hex_35.Thm_P2M_GlobalTheory_CompanionTheory_Ar_ArchBd_eval__div_eq_zero_4788bc993c2f
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_ArchBd_eval__div_eq_zero_4788bc993c2f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:11.558132+00:00
-- url     : https://prove2.me/theorems/9a35243a-e744-4a2a-99ec-4abcfe0d3baf
-- title:
--   P2 M Global Theory Companion Theory Ar Arch Bd eval  div eq zero 4788bc993c2f: P2 M Global Theory Companion Theory Ar Arch Bd eval  div eq zero 4788bc993c2f
-- statement:
--   The P2 M Global Theory Companion Theory Ar Arch Bd eval  div eq zero 4788bc993c2f construction uses the P2 M Global Theory Companion Theory Ar Arch Bd eval  div eq zero 4788bc993c2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBound.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBound.lean#L80-L89

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ArchBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GlobalTheory_CompanionTheory_Ar_ArchBd_eval__div_eq_zero_4788bc993c2f {S R T : Type} [CommRing S] [CommRing R] [Field T] (α : S →+* R) (β : S →+* T)
    (hk : ∀ f, α f = 0 → β f = 0) (P : Polynomial S) (t : R) (r s : S) (ht : P.eval₂ α t = 0)
    (hts : α s * t = α r) (hs : β s ≠ 0) : P.eval₂ β (β r / β s) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«ArchBd».«eval₂_div_eq_zero» := P2M_GlobalTheory_CompanionTheory_Ar_ArchBd_eval__div_eq_zero_4788bc993c2f
