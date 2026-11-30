-- Prove2me | Theorems.hex_ae.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_Inv_aExt_posOf
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.Inv.aExt_posOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:44:12.977416+00:00
-- url     : https://prove2.me/theorems/ae186621-2bdb-5e42-a3aa-f4dc244061b9
-- title:
--   Inv: a Ext pos Of
-- statement:
--   The Inv construction uses the a Ext pos Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CauchyBinetSumPositionedMinors.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CauchyBinetSumPositionedMinors.lean#L24-L33

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_00.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CauchyBinetSumPositionedMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.Inv
variable {Ψ : Type} {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.Inv.aExt_posOf (C : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω) (s : Ψ ⊕ Ψ)
    (j : Fin (n s)) (l : Fin (rk Ψ p q s)) : aExt C s j (posOf p q s l) = C s j l := by sorry
