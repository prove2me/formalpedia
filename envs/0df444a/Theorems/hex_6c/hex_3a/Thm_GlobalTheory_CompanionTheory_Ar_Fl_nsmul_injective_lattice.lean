-- Prove2me | Theorems.hex_6c.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Fl_nsmul_injective_lattice
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.nsmul_injective_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:29.879122+00:00
-- url     : https://prove2.me/theorems/6c3aa921-81d6-562b-9241-84b08571e0f7
-- title:
--   Fl: nsmul injective lattice
-- statement:
--   The Fl construction uses the nsmul injective lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DCompl.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DCompl.lean#L28-L35

import Definitions.hex_57.hex_c4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DBlock
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsLocalBasisStatement
import Definitions.hex_a0.hex_50.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DCompl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Fl.nsmul_injective_lattice (D : Datum H) {m : ℕ} (hm : m ≠ 0) {y y' : D.La} (h : m • y = m • y') : y = y' := by sorry
