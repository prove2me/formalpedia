-- Prove2me | Theorems.hex_77.hex_12.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CanonicalHarmonicGerms_column_apply
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.CanonicalHarmonicGerms.column_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:12:16.097363+00:00
-- url     : https://prove2.me/theorems/77127e65-4d9f-4014-84e3-338c801e156c
-- title:
--   Canonical Harmonic Germs: column apply
-- statement:
--   The Canonical Harmonic Germs construction uses the column apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/CanonicalHarmonicGerms.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/CanonicalHarmonicGerms.lean#L19-L20

import Mathlib
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_55.hex_bb.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_CanonicalHarmonicGerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CanonicalHarmonicGerms
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}

theorem GlobalTheory.IndefiniteRowSideFullHecke.CanonicalHarmonicGerms.column_apply {n : ℕ} (m : LtN Dw n →₀ ℕ) (b : Fin n) (ℓ : Lt1 Dw) :
    column m b ℓ = m ⟨ℓ.1, ℓ.2, b⟩ := by sorry

attribute [defeq] GlobalTheory.IndefiniteRowSideFullHecke.CanonicalHarmonicGerms.column_apply
