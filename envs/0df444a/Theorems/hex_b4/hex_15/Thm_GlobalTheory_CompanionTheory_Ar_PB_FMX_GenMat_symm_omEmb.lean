-- Prove2me | Theorems.hex_b4.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_GenMat_symm_omEmb
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat.symm_omEmb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:48:46.18367+00:00
-- url     : https://prove2.me/theorems/b4154115-4aca-5b73-a3a1-4cc6d2103a0c
-- title:
--   Gen Mat: symm om Emb
-- statement:
--   The Gen Mat construction uses the symm om Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GMatIsGenericFlag.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GMatIsGenericFlag.lean#L30-L31

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_7e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GMatIsGenericFlag
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
variable {Ψ : Type} {p q : ℕ} (Ω : Type) [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.GenMat.symm_omEmb (a : Fin q) : (blockEquiv p q).symm (omEmb p q a) = .inl a := by sorry
